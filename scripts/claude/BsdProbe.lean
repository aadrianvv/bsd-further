module

public meta import Lean

/-! `bsd_probe n` tries a list of closing tactics on the main goal, reports the first that works, and leaves the
goal untouched.  It is inserted into a copy of a file to find proofs that standard automation closes. -/

public meta section
namespace BsdProbe
open Lean Elab Tactic Meta

def candidates : List String :=
  ["rfl", "trivial", "assumption", "simp", "omega", "positivity", "linarith", "norm_num", "tauto", "ring",
   "fun_prop", "gcongr", "field_simp", "simpa", "decide", "bound", "norm_num [*]", "simp_all", "grind", "nlinarith",
   "aesop"]

/-- Run `stx` on the current single goal; `true` if it closes it with no error and no `sorry`. -/
def closes (stx : Syntax) (beats : Nat) : TacticM Bool := do
  let g ← getMainGoal
  let s ← saveState
  let ok ← try
      withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000 }) <| withCurrHeartbeats <|
        Term.withoutErrToSorry <| withoutRecover do
          evalTactic stx
          let rest ← getUnsolvedGoals
          if !rest.isEmpty then pure false
          else
            let e ← instantiateMVars (mkMVar g)
            pure (!e.hasSorry && !e.hasExprMVar)
    catch _ => pure false
  s.restore
  return ok

elab "bsd_probe " n:num : tactic => do
  if (← getUnsolvedGoals).length != 1 then return
  let env ← getEnv
  for c in candidates do
    match Parser.runParserCategory env `tactic c with
    | .error _ => continue
    | .ok stx =>
      if ← closes stx 10000 then
        logInfo m!"BSDPROBE {n.getNat} {c}"
        return

end BsdProbe
