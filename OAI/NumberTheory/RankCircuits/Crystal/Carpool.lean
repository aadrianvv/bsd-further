/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Passenger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

variable {s : Slot}

/-- Raw witness, no costs or affordability imposed. -/
def Carpool (x : (z.stageView s).Pt) (y : (z.Pool s).Pt) :=
  ∃ X, (z.stageView s).Projects X x ∧
    (z.Pool s).Projects ((z.main.poolLow s hiSlot).map X) y

namespace Carpool
variable {z} {x : (z.stageView s).Pt} {y : (z.Pool s).Pt}

lemma shift (h : z.Carpool x y) (a) :
    z.Carpool (x.shift a) (y.shift a) := by
  obtain ⟨X,r,t⟩ := h
  have e : gS.Tiny (a.val - a.val) := by rtrop
  refine ⟨_,r.shift e ((z.stageView s).up_val a), ?_⟩
  rw [CutMap.map_shift]
  exact t.shift e _

variable [PlaceAPI]

end Carpool
end OAI.NumberTheory.RankCircuits.Archive
