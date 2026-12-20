/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Tensoring a diagram by an object
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr

variable {C : Sheet} [C.Tensor] {N : Net} {X Y : C.Table N} {A B : C.Ob}
    {f : N.V → C.Arr}

@[simp] theorem right_one (X : C.Table N) : X.right 1 = X := by
  apply ext_obj
  · intro; rw [obj_right, mul_one]
  · intro; rw [arr_right, id_one, mul_one]

theorem Valid.right (hx : X.Valid) (A : C.Ob) : (X.right A).Valid :=
  fun e => (hx e).mul (by wt)

theorem IsHom.right (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {g : C.Arr} (hg : g :ₒ A ⟶ B) :
    (X.right A).IsHom (Y.right B) fun i => f i * g where
  on i := (hf.on i).mul hg
  comm e := by
    have := hf.on
    rwₒ [arr_right, arr_right, ← comp_mul_comp, ← comp_mul_comp, hf.comm, comp_id, id_comp]

theorem IsCut.right [C.Rectangle] {U : N.V → C.Cut}
    (hu : X.IsCut U) (hx : X.Valid) {W} (hw : W ≤ A.full) :
    (X.right A).IsCut fun i => U i * W where
  le i := Cut.mul_le_full (hu.le i) hw
  stable e := by
    have := hu.le
    rwₒ [arr_right, map_mul_id]
    exact mul_le_mul' (hu.stable e) le_rfl

theorem right_right (X : C.Table N) (A B : C.Ob) :
    (X.right A).right B = X.right (A * B) := by
  apply ext_obj <;> simp only [obj_right, arr_right, id_mul, mul_assoc, implies_true]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
