/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Quaternion

/-!
# Quaternionic coordinates
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

open scoped RealInnerProductSpace

instance : CharZero ℍ := ⟨fun _ _ h => Nat.cast_injective (R := ℝ)
  (congrArg (fun q : ℍ => q.re) h)⟩

def qi : ℍ := ⟨0, 1, 0, 0⟩
def qj : ℍ := ⟨0, 0, 1, 0⟩
def qk : ℍ := ⟨0, 0, 0, 1⟩

@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl
@[simp] lemma qk_re : qk.re = 0 := rfl
@[simp] lemma qk_imI : qk.imI = 0 := rfl
@[simp] lemma qk_imJ : qk.imJ = 0 := rfl
@[simp] lemma qk_imK : qk.imK = 1 := rfl

@[simp] lemma qi_mul_qi : qi * qi = -1 := by ext <;> simp
@[simp] lemma qi_mul_qj : qi * qj = qk := by ext <;> simp
@[simp] lemma qi_mul_qk : qi * qk = -qj := by ext <;> simp
@[simp] lemma qj_mul_qi : qj * qi = -qk := by ext <;> simp
@[simp] lemma qj_mul_qj : qj * qj = -1 := by ext <;> simp
@[simp] lemma qj_mul_qk : qj * qk = qi := by ext <;> simp
@[simp] lemma qk_mul_qi : qk * qi = qj := by ext <;> simp
@[simp] lemma qk_mul_qj : qk * qj = -qi := by ext <;> simp
@[simp] lemma qk_mul_qk : qk * qk = -1 := by ext <;> simp

@[simp] lemma star_qi : star qi = -qi := Quaternion.star_eq_neg.mpr rfl

@[simp] lemma star_qj : star qj = -qj := Quaternion.star_eq_neg.mpr rfl

@[simp] lemma star_qk : star qk = -qk := Quaternion.star_eq_neg.mpr rfl

/-- Standard orthonormal basis $(1, i, j, k)$. -/
def qb : OrthonormalBasis (Fin 4) ℝ ℍ :=
  .ofRepr Quaternion.linearIsometryEquivTuple

@[simp] lemma qb_zero : qb 0 = 1 := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_one : qb 1 = qi := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_two : qb 2 = qj := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_three : qb 3 = qk := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl

lemma re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

lemma real_inner_quat_def' (p q : ℍ) : ⟪p, q⟫ = (star p * q).re :=
  (real_inner_comm q p).trans (re_mul_comm q (star p))

lemma qRe_inner (p : ℍ) : ⟪p, (1 : ℍ)⟫ = p.re := by simp [Quaternion.inner_def]

lemma qRe_le (p : ℍ) : |p.re| ≤ ‖p‖ := by
  simpa [qRe_inner] using abs_real_inner_le_norm p 1

@[simp, norm_cast] lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) :=
  map_neg Quaternion.ofComplex _

@[simp, norm_cast] lemma coeComplex_star (z : ℂ) :
    ((starRingEnd ℂ z : ℂ) : ℍ) = star (z : ℍ) := by ext <;> simp

@[simp, norm_cast] lemma qcoe_ratCast (x : ℚ) : ((x : ℝ) : ℍ) = (x : ℍ) :=
  map_ratCast (algebraMap ℝ ℍ) _

lemma qi_mul_comm_iff (x : ℍ) : qi * x = x * qi ↔ x.imJ = 0 ∧ x.imK = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun q : ℍ => q.imJ) h
    have h₂ := congrArg (fun q : ℍ => q.imK) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    ext <;> simp [h₁, h₂]

end OAI.NumberTheory.BSD.RADCOM
