/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Space

/-!
# Inverses and pseudoinverses
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ η : Type}

namespace QMat

theorem pinv_eq_inv [Finite ι] {A : QMat ι ι} (h : IsUnit A) : A.pinv = A⁻¹ :=
  (inv_eq_of_mul_eq_one_left (isUnit_iff_isFullCol.mp h).pinv_mul_self).symm

theorem EntriesIn.inv [Finite ι] {A : QMat ι ι}
    {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
    {s : S} (h : A.EntriesIn s) : A⁻¹.EntriesIn s := by
  by_cases hu : IsUnit A
  · rw [← pinv_eq_inv hu]; exact h.pinv
  rw [inv_eq_zero_of_not_isUnit hu]; exact entriesIn_zero _

section Product

/- A sufficient condition for the reverse product law:
the inner spaces coincide. Also a coisometry or isometry leg
(using stronger orthogonality). -/

variable {A : QMat ι κ} {B : QMat κ η}

end Product

section Gram

variable (A : QMat ι κ)

variable {A}

end Gram
end QMat

theorem HMat.EntriesIn.inv [Finite ι] {A : HMat ι}
    {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
    {s : S} (h : A.EntriesIn s) : A⁻¹.EntriesIn s :=
  QMat.EntriesIn.inv h

end OAI.NumberTheory.BSD.RADCOM
