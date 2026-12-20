/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.RectAPI

/-!
# External product flags in a sheet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
variable (X Y : C.Ob)

/-- Rectangle on cuts of a pair of objects. -/
def rectCut (U : Set.Iic X.full) (V : Set.Iic Y.full) : Set.Iic (X * Y).full :=
  ⟨U.1 * V.1, Cut.mul_le_full U.2 V.2⟩

theorem lFlag_eq_push : X.lFlag Y = pushF (X.rectCut Y · ⊤) :=
  (X.via_lFlag Y).function_eq

theorem rFlag_eq_push : X.rFlag Y = pushF (X.rectCut Y ⊤) :=
  (X.via_rFlag Y).function_eq

theorem tensorFlag_eq : X.tensorFlag Y = rectF (X.rectCut Y) := by
  funext x y
  rw [tensorFlag, rectF, lFlag_eq_push, rFlag_eq_push]

theorem continuous_tensorFlag : Continuous (Function.uncurry (X.tensorFlag Y)) :=
  Continuous.cadd ((X.via_lFlag Y).continuous_map.comp continuous_fst)
    ((X.via_rFlag Y).continuous_map.comp continuous_snd)

variable [C.PureRects]

theorem isRect : IsRect (X.rectCut Y) where
  top := Subtype.ext (full_mul ..).symm
  inf u v x y := Subtype.ext (Cut.mul_inf_mul_cut u.2 v.2 x.2 y.2).symm
  len u v := Cut.len_mul u.2 v.2

theorem len_tensorFlag (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).len_rectF ..

theorem dil_tensorFlag (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dil_rectF ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
