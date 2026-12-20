/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Scalar
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import Mathlib.Data.Matrix.Basic

/-! Scalar matrices on columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Ob
open Arr
variable {K : Type*} [Field K] [C.Linear K] {τ : Type*} (X Y : C.Ob)

section
variable [Finite ι] [Finite κ]

theorem pr_mtrx_inc (M : Matrix ι κ K) (i j) :
    (X.colsStack ι).pr i ⊚ X.mtrx M ⊚ (X.colsStack κ).inc j = X.sca (M i j) :=
  Stack.pr_mat_inc _ _ (M := fun i j => X.sca (M i j)) (fun _ _ => X.sca_on _) i j

theorem mtrx_inc (M : Matrix ι κ K) (j) :
    X.mtrx M ⊚ (X.colsStack κ).inc j = X.col (fun i => M i j) :=
  Stack.mat_inc _ _ _ j

theorem mtrx_zero : X.mtrx (0 : Matrix ι κ K) = (X.cols κ).zero (X.cols ι) := by
  simp only [mtrx, Matrix.zero_apply, sca_zero]
  exact Stack.mat_zero ..

theorem mtrx_smul (x : K) (a : Matrix ι κ K) : X.mtrx (x • a) = x • X.mtrx a := by
  simp only [mtrx, Matrix.smul_apply, smul_eq_mul, ← smul_sca, Stack.mat_smul]

variable {f : C.Arr}

theorem mtrx_natural (M : Matrix ι κ K) (h : f :ₒ X ⟶ Y) :
    Y.mtrx M ⊚ f.cols κ = f.cols ι ⊚ X.mtrx M := by
  rw [Arr.cols_eq κ h, Arr.cols_eq ι h]
  unfold mtrx colsMap
  rw [Stack.mat_diag, Stack.diag_mat]
  · simp only [sca_comp _ h.tgt, comp_sca _ h.src]
  all_goals exact fun _ => h

theorem mtrx_diagonal [DecidableEq ι] (d : ι → K) :
    X.mtrx (Matrix.diagonal d) = (X.colsStack ι).diag (X.colsStack ι) (fun i => X.sca (d i)) := by
  rw [Stack.diag_eq_mat]
  · unfold mtrx
    simp only [Matrix.diagonal_apply, apply_ite (X.sca),sca_zero,colsStack_part]
  · exact fun _ => X.sca_on _

theorem mtrx_one [DecidableEq ι] : X.mtrx (1 : Matrix ι ι K) = (X.cols ι).id := by
  change X.mtrx (Matrix.diagonal (fun _ => 1)) = _
  rw [mtrx_diagonal, X.sca_one]
  exact (X.colsStack ι).diag_id

theorem map_mtrx_box_le (M : Matrix ι κ K) {U : C.Cut} (h : U ≤ X.full) :
    (X.mtrx M).map ((X.colsStack κ).box (fun _ => U)) ≤
      (X.colsStack ι).box (fun _ => U) := by
  rw [mtrx,Stack.map_mat_box_le_iff]
  · exact fun i j => (C.scalar K (M i j)).stable X U h
  · exact fun i j => X.sca_on _

end

open scoped Matrix

section
variable [Fintype κ] [Finite ι] [Finite τ]

theorem mtrx_mul (M : Matrix ι κ K) (N : Matrix κ τ K) :
    X.mtrx (M * N) = X.mtrx M ⊚ X.mtrx N := by
  unfold mtrx
  rw [Stack.mat_comp_mat]
  · simp only [Matrix.mul_apply, sca_sumAll, sca_mul, colsStack_part]
  · exact fun i j => X.sca_on _

theorem mono_mtrx [DecidableEq ι] (M : Matrix κ ι K) (N : Matrix ι κ K) (h : N * M = 1) :
    (X.mtrx M).Mono := by
  apply mono_of_left_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, src_mtrx]

theorem epi_mtrx [DecidableEq ι] (M : Matrix ι κ K) (N : Matrix κ ι K) (h : M * N = 1) :
    (X.mtrx M).Epi := by
  apply epi_of_right_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, tgt_mtrx]

@[wt] theorem iso_mtrx_unit [DecidableEq κ] (M : (Matrix κ κ K)ˣ) :
    (X.mtrx (M : Matrix κ κ K)).Iso :=
  ⟨X.mono_mtrx _ _ M.inv_val, X.epi_mtrx _ _ M.val_inv⟩

theorem iso_mtrx [DecidableEq κ] {M : Matrix κ κ K} (h : IsUnit M) : (X.mtrx M).Iso := by
  obtain ⟨M,rfl⟩ := h
  exact X.iso_mtrx_unit M

end
end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
