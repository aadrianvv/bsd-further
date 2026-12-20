/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Data.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Sel
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Scalar
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mtrx

/-!
# Operators and column selection

Linearity and submatrix identities.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {W : C.Ob} {ι κ ρ τ : Type*}
    [Finite ι] [Finite κ] [Finite ρ] [Finite τ]
    {K : Type*} [Field K]

namespace Ob
open Arr
variable (W)
variable (f : ρ → ι) (g : τ → κ)

section
variable (M : Matrix ι κ W.End)

theorem sel_opMat :
    W.sel f ⊚ W.opMat M = W.opMat (M.submatrix f _root_.id) := by
  rw [W.eq_opMat_iff _ ⟨rfl,rfl⟩]
  intro i j
  rw [comp_assoc, pr_sel_assoc, pr_opMat_inc]
  rfl

theorem opMat_scatter :
    W.opMat M ⊚ W.scatter g = W.opMat (M.submatrix _root_.id g) := by
  rw [W.eq_opMat_iff _ ⟨rfl,rfl⟩]
  intro i j
  rw [comp_assoc, scatter_inc, pr_opMat_inc]
  rfl

end

variable [C.Linear K] (M : Matrix ι κ K)

theorem opMat_algebraMap :
    W.opMat (M.map (algebraMap K W.End)) = W.mtrx M := rfl

theorem opCol_algebraMap (p : ι → K) :
    W.opCol (fun i => algebraMap K W.End (p i)) = W.col p := rfl

theorem sel_mtrx :
    W.sel f ⊚ W.mtrx M = W.mtrx (M.submatrix f _root_.id) :=
  W.sel_opMat f (M.map (algebraMap K W.End))

theorem mtrx_scatter :
    W.mtrx M ⊚ W.scatter g = W.mtrx (M.submatrix _root_.id g) :=
  W.opMat_scatter g (M.map (algebraMap K W.End))

variable (K) [DecidableEq ι]

theorem sel_eq_mtrx :
    W.sel f = W.mtrx ((1 : Matrix ι ι K).submatrix f _root_.id) := by
  rw [← sel_mtrx, mtrx_one, comp_id]
  rfl

theorem scatter_eq_mtrx :
    W.scatter f = W.mtrx ((1 : Matrix ι ι K).submatrix _root_.id f) := by
  rw [← mtrx_scatter, mtrx_one, id_comp]
  rfl

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
