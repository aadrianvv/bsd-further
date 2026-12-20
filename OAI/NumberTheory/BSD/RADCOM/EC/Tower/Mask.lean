/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Splitting matrices into color components

Given a color function `c : ι → C`, write `A.rowsOn (c ⁻¹' {a})`, `A.colsOn (c ⁻¹' {a})`
and (Hermitian) `A.onSet (c ⁻¹' {a})` for projections to the color-`a` components.
If the matrix respects colors then all three projections coincide.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion Classical

variable {ι κ γ C S : Type} [SetLike S ℍ]

namespace QMat

section
variable (A : QMat ι κ)

theorem sum_rowsOn [Fintype C] (c : ι → C) : ∑ a, A.rowsOn (c ⁻¹' {a}) = A := by
  refine ext fun i j => ?_
  simp [rowsOn_apply]

theorem sum_colsOn [Fintype C] (d : κ → C) : ∑ a, A.colsOn (d ⁻¹' {a}) = A := by
  refine ext fun i j => ?_
  simp [colsOn_apply]

theorem add_colsOn_bool (d : κ → Bool) :
    A.colsOn (d ⁻¹' {false}) + A.colsOn (d ⁻¹' {true}) = A := by
  simpa only [Fintype.sum_bool, add_comm] using A.sum_colsOn d

theorem colored_const_left_iff_colsOn (d : κ → C) (a : C) :
    A.Colored (fun _ => a) d ↔ A.colsOn (d ⁻¹' {a}) = A := by
  rw [colsOn_eq_self]
  exact ⟨fun h _ _ p => (h.color p).symm, fun h => ⟨fun _ _ p => Eq.symm (h p), fun _ _ => trivial⟩⟩

end

variable {K : C → S} {c : ι → C} {d : κ → C} {e : γ → C} {A : QMat ι κ}

theorem Graded.rowsOn_eq_colsOn (h : A.Graded K c d) (s : Set C) :
    A.rowsOn (c ⁻¹' s) = A.colsOn (d ⁻¹' s) := by
  refine ext fun i j => ?_
  by_cases p : A i j = 0
  · simp [rowsOn_apply, colsOn_apply, p]
  · simp [rowsOn_apply, colsOn_apply, h.color p]

theorem Graded.rowsOn [ZeroMemClass S ℍ] (h : A.Graded K c d) (s : Set ι) :
    (A.rowsOn s).Graded K c d := by
  refine ⟨fun _ _ p => h.color ((rowsOn_ne_zero_iff ..).mp p).2, fun i j => ?_⟩
  rw [rowsOn_apply]
  split
  · exact h.mem i j
  · exact zero_mem _

theorem Graded.colsOn [ZeroMemClass S ℍ] (h : A.Graded K c d) (s : Set κ) :
    (A.colsOn s).Graded K c d := by
  refine ⟨fun _ _ p => h.color ((colsOn_ne_zero_iff ..).mp p).2, fun i j => ?_⟩
  rw [colsOn_apply]
  split
  · exact h.mem i j
  · exact zero_mem _

-- Moving a mask through a color-preserving matrix.
theorem Graded.rowsOn_mul_eq (h : A.Graded K c d) (B : QMat κ γ) (s : Set C) :
    (A * B).rowsOn (c ⁻¹' s) = A * B.rowsOn (d ⁻¹' s) := by
  rw [rowsOn_mul, h.rowsOn_eq_colsOn, mul_rowsOn]

end QMat

namespace HMat

namespace Graded

variable {K : C → S} {c : ι → C} {A : HMat ι}

theorem onSet [ZeroMemClass S ℍ] (h : A.Graded K c) (s : Set ι) :
    (A.onSet s).Graded K c :=
  (h.mat.rowsOn _).colsOn _

theorem onSet_eq_colsOn (h : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat = A.mat.colsOn (c ⁻¹' s) := by
  rw [mat_onSet, h.mat.rowsOn_eq_colsOn, QMat.colsOn_idem]

theorem onSet_eq_rowsOn (h : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat = A.mat.rowsOn (c ⁻¹' s) := by
  rw [h.onSet_eq_colsOn, h.mat.rowsOn_eq_colsOn]

theorem sum_onSet [Fintype C] (h : A.Graded K c) : ∑ a, A.onSet (c ⁻¹' {a}) = A := by
  apply ext
  simp only [mat_sum, h.onSet_eq_rowsOn]
  exact A.mat.sum_rowsOn _

theorem add_onSet_bool {K : Bool → S} {c : ι → Bool} (h : A.Graded K c) :
    A.onSet (c ⁻¹' {false}) + A.onSet (c ⁻¹' {true}) = A := by
  simpa only [Fintype.sum_bool, add_comm] using h.sum_onSet

end Graded

end HMat

end OAI.NumberTheory.BSD.RADCOM
