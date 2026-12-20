/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.ByLeft
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]
    (i : SlotV) (v : W.Place) (h : ℝ)

/-- Evaluation on reduction at v, duration h, vertex i. -/
abbrev localV : (W.R P).Map W.C :=
  (W.vertex P i).byLeft (v.tape h) (fun X => (W.bundle_vertex i X).flat)

theorem ob_localV (X) : (W.localV P i v h).ob X = v.red h ((W.vertex P i).ob X) :=
  Sheet.Map.ob_byLeft ..

theorem arr_localV (f) : (W.localV P i v h).arr f = v.redArr h ((W.vertex P i).arr f) :=
  Sheet.Map.arr_byLeft ..

variable [Wide W.Neutral] [WideTensor W.Neutral]
local notation "N₀" => W.C.narrow W.Neutral

end OAI.NumberTheory.BSD.RADCOM.Coh
