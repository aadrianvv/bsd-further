import Lean
/-!
List project theorems whose statement already exists elsewhere.

`T id name`   a project theorem (numbered in the order printed)
`M id name`   a theorem outside the project with exactly the same statement (up to bound variable names,
              binder kinds and universe parameter names)
`G id id ...` project theorems that share one statement

usage: twins ROOT_MODULE OUT_FILE     (LEAN_PATH must contain every .olean)
-/
open Lean

/-- The statement with universe parameters renamed by order of first use. -/
def normType (ci : ConstantInfo) : Expr :=
  if ci.levelParams.isEmpty then ci.type else
  let ps := (collectLevelParams {} ci.type).params
  let rest := ci.levelParams.filter fun p => !ps.contains p
  let all := ps.toList ++ rest
  let new := (List.range all.length).map fun i => Level.param (Name.mkNum `u i)
  ci.type.instantiateLevelParams all new

def usable (n : Name) : Bool := !n.isInternal && !isPrivateName n

unsafe def run (root : Name) (out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := false)
  let mods := env.allImportedModuleNames
  let isOAI := mods.map fun m => m.getRoot == `OAI
  -- project theorems by statement
  let mut mine : Std.HashMap Expr (Array Name) := {}
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      match env.getModuleIdxFor? n with
      | some idx =>
        if isOAI[idx.toNat]! && !n.isInternal then
          let t := normType ci
          mine := mine.insert t ((mine.getD t #[]).push n)
          count := count + 1
      | none => pure ()
  IO.eprintln s!"{count} project theorems, {mine.size} distinct statements"
  let h ← IO.FS.Handle.mk out .write
  let mut ids : Std.HashMap Name Nat := {}
  let mut next := 0
  let mut hits := 0
  -- theorems outside the project with one of those statements
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      match env.getModuleIdxFor? n with
      | some idx =>
        if !isOAI[idx.toNat]! && usable n then
          -- cheap filter first: the hash ignores universe names only when there are none
          let t := normType ci
          if let some ns := mine[t]? then
            for m in ns do
              let id ← match ids[m]? with
                | some i => pure i
                | none => do
                  let i := next
                  h.putStrLn s!"T {i} {m}"
                  pure i
              if !ids.contains m then
                ids := ids.insert m id
                next := next + 1
              h.putStrLn s!"M {id} {n}"
              hits := hits + 1
      | none => pure ()
  let mut groups := 0
  for (_, ns) in mine.toList do
    if ns.size > 1 then
      let mut line := "G"
      for m in ns do
        let id ← match ids[m]? with
          | some i => pure i
          | none => do
            let i := next
            h.putStrLn s!"T {i} {m}"
            pure i
        if !ids.contains m then
          ids := ids.insert m id
          next := next + 1
        line := line ++ s!" {id}"
      h.putStrLn line
      groups := groups + 1
  h.flush
  IO.eprintln s!"done: {hits} matches outside the project, {groups} groups of equal statements inside it"

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [root, out] => run root.toName out; return 0
  | _ => IO.eprintln "usage: twins ROOT_MODULE OUT_FILE"; return 1
