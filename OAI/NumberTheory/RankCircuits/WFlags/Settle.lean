/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Transit
public import OAI.NumberTheory.RankCircuits.Weave.Settled

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace SQ.Setup
open Square Square.Curve
open scoped Square.CastFees

variable [Passage]
variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}
variable (hs : s.Good k.f) (hx : k.f.Mod x)
variable {F : (z.X s).Flag} (hf : F.Fits k.f)
include hs hx hf

lemma dg_strong [PassagePlus] {q : Scale} (lo : k.Ω < q) (hi : q ≤ z.G)
    (st : z.Settled s q F)
    (cost : k.f.Mod ((z.slot s x k.base).dg F)) :
    (k.body s x).dg F =ₐ[k.f.v] (z.slot s x k.base).dg F := by
  refine k.dg_via_stable hs hx hf lo hi (fun _ go => ?_) cost
  exact ⟨fun t => Sub.leAt_eye.mpr (go _ (st.pieced t)),
    fun a p => Sub.leAt_eye.mpr (go _ (st.scalar a (by trop)))⟩

end SQ.Setup
end OAI.NumberTheory.RankCircuits
