import Lean
/-!
Dump what the compiled proof really uses, as a set of implications a later pass can close under.

For every constant defined in a module whose name starts with `OAI` the dump holds a small graph of *nodes*.
Node 0 stands for the constant itself.  Every other node stands for a piece of its type or value that is only
needed under a condition:

* an argument passed to a project definition or theorem is needed only if that *parameter* is used;
* an argument of a structure constructor is needed only if that *field* is read somewhere;
* the value of a `let`/`have` is needed only if the bound variable is used.

A node lists the project constants it mentions (`r`), the parameters, fields and local variables it uses, and
its conditional children (`E`).  A reader starts from the root theorem and closes under: a live node makes its
constants and uses live; a live node with a live condition makes the child live.

usage: dump ROOT_MODULE OUT_FILE     (LEAN_PATH must contain every .olean)
-/
open Lean

structure SInfo where
  sid : Nat
  ind : Name
  ctor : Name
  nparams : Nat
  nfields : Nat
  deriving Inhabited

structure Ctx where
  ids : Std.HashMap Name Nat
  ctors : Std.HashMap Name SInfo
  elims : Std.HashMap Name (SInfo × Nat)   -- eliminator ↦ (structure, index of the minor premise)
  inds : Std.HashMap Name SInfo
  nparams : Array Nat                       -- tracked leading parameters of each constant

abbrev Key := Nat
@[inline] def fieldKey (s : SInfo) (i : Nat) : Key := 3 * (s.sid * 4096 + i)
@[inline] def paramKey (cid j : Nat) : Key := 3 * (cid * 256 + j) + 1
@[inline] def locKey (k : Nat) : Key := 3 * k + 2

def keyStr (k : Key) : String :=
  match k % 3 with
  | 0 => s!"f{k / 3}"
  | 1 => s!"p{k / 3 / 256}.{k / 3 % 256}"
  | _ => s!"l{k / 3}"

structure Node where
  refs : Std.HashSet Nat := {}
  uses : Std.HashSet Key := {}
  edges : Array (Key × Nat) := #[]          -- (condition, child)
  seen : Std.HashSet (USize × Nat) := {}
  deriving Inhabited

structure St where
  nodes : Array Node := #[{}]
  memo : Std.HashMap (USize × Nat) Nat := {}
  nextLoc : Nat := 0
  nextEnv : Nat := 1
  steps : Nat := 0
  isMeta : Bool := false
  inValue : Bool := false
  lits : Std.HashSet Name := {}

/-- What each de Bruijn index stands for.  `id` identifies the binder stack (0 is never a real stack). -/
structure Env where
  id : Nat := 1
  stack : List (Option Key) := []

abbrev M := StateRefT St IO

def stepLimit : Nat := 6000000

def isMetaName (n : Name) : Bool :=
  match n.components with
  | `Lean :: c :: _ => !(c == `Grind || c == `Omega || c == `Order || c == `RArray || c == `ofReduceBool
      || c == `reduceBool || c == `trustCompiler || c == `Internal || c == `Sym)
  | `Qq :: _ | `Aesop :: _ => true
  | `Mathlib :: `Meta :: _ | `Mathlib :: `Tactic :: _ => true
  | _ => false

/-- Constants only metaprogram code mentions in a *value* (tactic proofs leave `Mathlib.Tactic.*` lemmas in
ordinary definitions, so those do not count there). -/
def isMetaStrict (n : Name) : Bool :=
  match n.components with
  | `Lean :: c :: _ => c == `Elab || c == `Meta || c == `Parser || c == `PrettyPrinter || c == `Macro
      || c == `Syntax || c == `ParserDescr || c == `TrailingParserDescr || c == `Expr || c == `Core
      || c == `MacroM || c == `TSyntax || c == `SourceInfo || c == `MVarId || c == `Environment
      || c == `registerBuiltinAttribute || c == `registerTagAttribute || c == `registerSimpAttr
      || c == `registerLabelAttr || c == `LabelExtension || c == `SimpExtension
  | `Qq :: _ | `Aesop :: _ => true
  | _ => false

def isNameCtor (n : Name) : Bool :=
  n == ``Lean.Name.mkStr || n == ``Lean.Name.str || n == ``Lean.Name.mkNum || n == ``Lean.Name.num
    || n == ``Lean.Name.mkSimple || n == ``Lean.Name.mkStr1 || n == ``Lean.Name.mkStr2 || n == ``Lean.Name.mkStr3
    || n == ``Lean.Name.mkStr4 || n == ``Lean.Name.mkStr5 || n == ``Lean.Name.mkStr6 || n == ``Lean.Name.mkStr7
    || n == ``Lean.Name.mkStr8

/-- The name a closed `Name` literal denotes. -/
partial def nameLit? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const fn _ =>
    let args := e.getAppArgs
    if fn == ``Lean.Name.anonymous then some .anonymous
    else if (fn == ``Lean.Name.mkStr || fn == ``Lean.Name.str) && args.size == 2 then
      match args[1]! with
      | .lit (.strVal s) => (nameLit? args[0]!).map (·.str s)
      | _ => none
    else if (fn == ``Lean.Name.mkNum || fn == ``Lean.Name.num) && args.size == 2 then
      match args[1]! with
      | .lit (.natVal k) => (nameLit? args[0]!).map (·.num k)
      | _ => none
    else if isNameCtor fn then
      args.foldl (init := some Name.anonymous) fun acc a =>
        match acc, a with
        | some p, .lit (.strVal s) => some (p.str s)
        | _, _ => none
    else none
  | _ => none

/-- A constant from outside the project: remember whether it marks metaprogram code. -/
@[inline] def noteExt (n : Name) : M Unit := do
  let s ← get
  if !s.isMeta then
    if (if s.inValue then isMetaStrict n else isMetaName n) then set { s with isMeta := true }

@[inline] def addRef (cur i : Nat) : M Unit :=
  modify fun s => { s with nodes := s.nodes.modify cur fun n => { n with refs := n.refs.insert i } }

@[inline] def addUse (cur : Nat) (k : Key) : M Unit :=
  modify fun s => { s with nodes := s.nodes.modify cur fun n => { n with uses := n.uses.insert k } }

@[inline] def addEdge (cur : Nat) (k : Key) (child : Nat) : M Unit :=
  modify fun s => { s with nodes := s.nodes.modify cur fun n => { n with edges := n.edges.push (k, child) } }

def newNode : M Nat := modifyGet fun s => (s.nodes.size, { s with nodes := s.nodes.push {} })

def freshLoc : M Key := modifyGet fun s => (locKey s.nextLoc, { s with nextLoc := s.nextLoc + 1 })

def push (env : Env) (k : Option Key) : M Env :=
  modifyGet fun s => ({ id := s.nextEnv + 1, stack := k :: env.stack }, { s with nextEnv := s.nextEnv + 1 })

/-- Marks a subterm as visited from this node; true when it already was. -/
def visited (cur : Nat) (key : USize × Nat) : M Bool := do
  if (← get).nodes[cur]!.seen.contains key then return true
  modify fun s => { s with steps := s.steps + 1,
                           nodes := s.nodes.modify cur fun n => { n with seen := n.seen.insert key } }
  return false

/-- A reference that does not supply parameters `start..`: assume they are all used. -/
def escape (c : Ctx) (cur i start : Nat) : M Unit := do
  let np := c.nparams[i]!
  for j in [start:np] do addUse cur (paramKey i j)

mutual
unsafe def go (c : Ctx) (env : Env) (cur : Nat) (e : Expr) : M Unit := do
  match e with
  | .bvar i =>
    match env.stack[i]? with
    | some (some k) => addUse cur k
    | _ => pure ()
  | .sort _ | .lit _ | .fvar _ | .mvar _ => pure ()
  | .const n _ =>
    match c.ids[n]? with
    | some i => addRef cur i; escape c cur i 0
    | none => noteExt n
  | _ =>
    if (← get).steps > stepLimit then return
    if (← visited cur (ptrAddrUnsafe e, if e.looseBVarRange == 0 then 0 else env.id)) then return
    match e with
    | .app .. => goApp c env cur e
    | .lam _ t b _ | .forallE _ t b _ =>
      go c env cur t
      go c (← push env none) cur b
    | .letE _ t v b _ =>
      let k ← freshLoc
      boundary c env cur k t
      boundary c env cur k v
      go c (← push env (some k)) cur b
    | .mdata _ x => go c env cur x
    | .proj tn i x =>
      if let some s := c.inds[tn]? then addUse cur (fieldKey s i)
      go c env cur x
    | _ => pure ()

/-- `a` is needed from node `cur` only when `k` is used: give it a node of its own. -/
unsafe def boundary (c : Ctx) (env : Env) (cur : Nat) (k : Key) (a : Expr) : M Unit := do
  match a with
  | .sort _ | .lit _ | .fvar _ | .mvar _ => return
  | _ => pure ()
  let key : USize × Nat := (ptrAddrUnsafe a, if a.looseBVarRange == 0 then 0 else env.id)
  let child ← match (← get).memo[key]? with
    | some ch => pure ch
    | none => do
      let ch ← newNode
      modify fun s => { s with memo := s.memo.insert key ch }
      go c env ch a
      pure ch
  addEdge cur k child

unsafe def goApp (c : Ctx) (env : Env) (cur : Nat) (e : Expr) : M Unit := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const n _ =>
    if isNameCtor n then
      match nameLit? e with
      | some nm => modify fun s => { s with lits := s.lits.insert nm }
      | none => for a in args do go c env cur a
    else
    match c.ids[n]? with
    | none =>
      noteExt n
      for a in args do go c env cur a
    | some i =>
      addRef cur i
      match c.ctors[n]? with
      | some s =>
        for idx in [0:args.size] do
          let a := args[idx]!
          if idx ≥ s.nparams && idx < s.nparams + s.nfields then
            boundary c env cur (fieldKey s (idx - s.nparams)) a
          else go c env cur a
      | none =>
        match c.elims[n]? with
        | some (s, mi) =>
          if mi < args.size then
            for idx in [0:args.size] do
              if idx != mi then go c env cur args[idx]!
            let mut env' := env
            let mut body := args[mi]!
            let mut ok := true
            for j in [0:s.nfields] do
              if ok then
                match body with
                | .lam _ t b _ =>
                  let k ← freshLoc
                  -- using the binder means reading the field
                  let x ← newNode
                  addUse x (fieldKey s j)
                  addEdge cur k x
                  boundary c env' cur k t
                  env' ← push env' (some k)
                  body := b
                | _ => ok := false
            if !ok then
              for j in [0:s.nfields] do addUse cur (fieldKey s j)
            go c env' cur body
          else
            for j in [0:s.nfields] do addUse cur (fieldKey s j)
            for a in args do go c env cur a
        | none =>
          let np := c.nparams[i]!
          for idx in [0:args.size] do
            let a := args[idx]!
            if idx < np then boundary c env cur (paramKey i idx) a else go c env cur a
          escape c cur i args.size
  | .lam .. =>
    -- a beta redex binds its arguments like `let`
    let mut env' := env
    let mut body := fn
    let mut used := 0
    for a in args do
      match body with
      | .lam _ t b _ =>
        let k ← freshLoc
        boundary c env' cur k t
        boundary c env cur k a
        env' ← push env' (some k)
        body := b
        used := used + 1
      | _ => pure ()
    go c env' cur body
    for idx in [used:args.size] do go c env cur args[idx]!
  | _ =>
    go c env cur fn
    for a in args do go c env cur a
end

def fmtRefs (xs : Std.HashSet Nat) : String :=
  xs.fold (init := "") fun acc x => acc ++ " " ++ toString x

def fmtKeys (xs : Std.HashSet Key) : String :=
  xs.fold (init := "") fun acc x => acc ++ " " ++ keyStr x

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .opaqueInfo _ => "opq" | .axiomInfo _ => "ax"
  | .quotInfo _ => "quot" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def countLam : Expr → Nat → Nat
  | .lam _ _ b _, n => countLam b (n + 1)
  | _, n => n

def countPi : Expr → Nat → Nat
  | .forallE _ _ b _, n => countPi b (n + 1)
  | _, n => n

/-- Every project constant, field and parameter the expression can touch, without conditions. -/
def coarse (c : Ctx) (e : Expr) : M Unit := do
  for n in e.getUsedConstants do
    match c.ids[n]? with
    | some i =>
      addRef 0 i
      escape c 0 i 0
      if let some s := c.ctors[n]? then
        for j in [0:s.nfields] do addUse 0 (fieldKey s j)
      if let some s := c.inds[n]? then
        for j in [0:s.nfields] do addUse 0 (fieldKey s j)
      if let some (s, _) := c.elims[n]? then
        for j in [0:s.nfields] do addUse 0 (fieldKey s j)
    | none => noteExt n

unsafe def analyse (c : Ctx) (id : Nat) (n : Name) (ci : ConstantInfo) : M Unit := do
  let np := c.nparams[id]!
  -- type: each parameter's type is needed only with the parameter
  let mut env : Env := {}
  let mut t := ci.type
  match ci, c.ctors[n]? with
  | .ctorInfo _, some s =>
    for idx in [0:s.nparams + s.nfields] do
      match t with
      | .forallE _ d b _ =>
        if idx < s.nparams then
          go c env 0 d
          env ← push env none
        else
          let k := fieldKey s (idx - s.nparams)
          boundary c env 0 k d
          env ← push env (some k)
        t := b
      | _ => pure ()
  | _, _ =>
    for j in [0:np] do
      match t with
      | .forallE _ d b _ =>
        boundary c env 0 (paramKey id j) d
        env ← push env (some (paramKey id j))
        t := b
      | _ => pure ()
  go c env 0 t
  if let .inductInfo iv := ci then
    for ct in iv.ctors do
      if let some j := c.ids[ct]? then addRef 0 j
  if let .ctorInfo cv := ci then
    if let some j := c.ids[cv.induct]? then addRef 0 j
  -- value: the same parameters, bound by the leading lambdas
  let val? : Option Expr := match ci with
    | .thmInfo v => some v.value | .defnInfo v => some v.value | .opaqueInfo v => some v.value | _ => none
  if let some v := val? then
    modify fun s => { s with inValue := true }
    let mut venv : Env := {}
    let mut b := v
    for j in [0:np] do
      match b with
      | .lam _ _ body _ =>
        venv ← push venv (some (paramKey id j))
        b := body
      | _ => pure ()
    go c venv 0 b
  if (← get).steps > stepLimit then
    -- too large to follow piece by piece
    modify fun s => { s with inValue := false }
    coarse c ci.type
    modify fun s => { s with inValue := true }
    if let some v := val? then coarse c v

unsafe def run (root : Name) (out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := false)
  let mods := env.allImportedModuleNames
  let isOAI := mods.map fun m => m.getRoot == `OAI
  let names : Array (Name × ConstantInfo × Nat) := env.constants.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some idx => if isOAI[idx.toNat]! then acc.push (n, ci, idx.toNat) else acc
    | none => acc
  let ids : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i].1 i
    return m
  let mut ctors : Std.HashMap Name SInfo := {}
  let mut elims : Std.HashMap Name (SInfo × Nat) := {}
  let mut inds : Std.HashMap Name SInfo := {}
  let mut sinfos : Array SInfo := #[]
  for (n, ci, _) in names do
    if let .inductInfo iv := ci then
      if iv.numIndices == 0 && !iv.isRec then
        if let [ctor] := iv.ctors then
          if let some (.ctorInfo cv) := env.find? ctor then
            if cv.numFields > 0 && cv.numFields < 4096 then
              let s : SInfo := { sid := sinfos.size, ind := n, ctor, nparams := iv.numParams, nfields := cv.numFields }
              sinfos := sinfos.push s
              ctors := ctors.insert ctor s
              inds := inds.insert n s
              elims := elims.insert (n ++ `rec) (s, iv.numParams + 1)
              elims := elims.insert (n ++ `casesOn) (s, iv.numParams + 2)
              elims := elims.insert (n ++ `recOn) (s, iv.numParams + 2)
  let nparams : Array Nat := names.map fun (n, ci, _) =>
    if isAuxRecursor env n then 0 else
    match ci with
    | .thmInfo v => min 255 (min (countLam v.value 0) (countPi v.type 0))
    | .defnInfo v => min 255 (min (countLam v.value 0) (countPi v.type 0))
    | .opaqueInfo v => min 255 (min (countLam v.value 0) (countPi v.type 0))
    | _ => 0
  let c : Ctx := { ids, ctors, elims, inds, nparams }
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn "V 2"
  for i in [0:mods.size] do
    if isOAI[i]! then h.putStrLn s!"M {i} {mods[i]!}"
  for s in sinfos do
    let fields : Array Name := match env.find? s.ctor with
      | some ci => Id.run do
        let mut t := ci.type
        let mut acc := #[]
        for i in [0:s.nparams + s.nfields] do
          match t with
          | .forallE nm _ b _ =>
            if i ≥ s.nparams then acc := acc.push nm
            t := b
          | _ => pure ()
        return acc
      | none => #[]
    h.putStrLn s!"S {s.sid} {ids[s.ind]!} {ids.getD s.ctor 0} {s.nparams} {s.nfields} {" ".intercalate (fields.toList.map toString)}"
  let mut count := 0
  let mut big := 0
  for (n, ci, midx) in names do
    let id := ids[n]!
    let (l0, l1) := match declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    h.putStrLn s!"C {id} {kindOf ci} {midx} {l0} {l1} {n}"
    let aux := isAuxRecursor env n || (match ci with | .recInfo _ => true | _ => false)
    if aux then
      match ids[n.getPrefix]? with
      | some p => h.putStrLn s!"N 0\nr {p} |"
      | none => pure ()
    else
      let np := nparams[id]!
      if np > 0 then
        let pnames : Array Name := Id.run do
          let mut t := ci.type
          let mut acc := #[]
          for _ in [0:np] do
            match t with
            | .forallE nm _ b _ => acc := acc.push nm; t := b
            | _ => pure ()
          return acc
        h.putStrLn s!"P {np} {" ".intercalate (pnames.toList.map fun x => (toString x).replace " " "_")}"
      let ((), st) ← (analyse c id n ci).run {}
      if st.steps > stepLimit then big := big + 1
      -- keep nodes that say something, or lead to one that does
      let nodes := st.nodes
      let mut keep : Array Bool := nodes.map fun nd => !nd.refs.isEmpty || !nd.uses.isEmpty
      let mut changed := true
      while changed do
        changed := false
        for k in [0:nodes.size] do
          if !keep[k]! then
            if nodes[k]!.edges.any fun (_, ch) => keep[ch]! then
              keep := keep.set! k true
              changed := true
      for k in [0:nodes.size] do
        if keep[k]! || k == 0 then
          let nd := nodes[k]!
          h.putStrLn s!"N {k}"
          if !nd.refs.isEmpty || !nd.uses.isEmpty then
            h.putStrLn s!"r{fmtRefs nd.refs} |{fmtKeys nd.uses}"
          for (key, ch) in nd.edges do
            if keep[ch]! then h.putStrLn s!"E {keyStr key} {ch}"
      if st.isMeta && !(match ci with | .thmInfo _ => true | _ => false) then h.putStrLn "x"
      for nm in st.lits do
        if !nm.isAnonymous then h.putStrLn s!"n {nm}"
    count := count + 1
    if count % 20000 == 0 then IO.eprintln s!"{count} / {names.size}"
  h.flush
  IO.eprintln s!"done: {names.size} constants, {sinfos.size} structures, {mods.size} modules, {big} followed coarsely"

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [root, out] => run root.toName out; return 0
  | _ => IO.eprintln "usage: dump ROOT_MODULE OUT_FILE"; return 1
