/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Reindexing penalties
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

variable {L M ι κ : Type*}

namespace Pens
variable (p : Pens ι L)

lemma map_reindex (f : L → M) (g : κ → ι) :
    (p.reindex g).map f = (p.map f).reindex g := rfl

end Pens

namespace Deg

variable [Fintype ι] [Fintype κ] (D : Deg L ℝ) (p : Pens ι L) [ValLat L]

@[simp] lemma penalize_reindex_equiv (e : κ ≃ ι) :
    D.penalize (p.reindex e) = D.penalize p := by
  simp [penalize]

variable [Nonempty L]

@[simp] lemma PHi_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.PHi (p.reindex e) t = D.PHi p t := by
  simp [PHi]

end Deg
end OAI.NumberTheory.BSD.RADCOM
