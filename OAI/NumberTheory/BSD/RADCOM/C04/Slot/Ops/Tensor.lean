/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Restriction families under tensor by a neutral bundle
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Coh Arr

variable {W : Coh} [W.Here]
    {P : GoodSet} {X : W.C.Radial} {F : W.C.RF} {Z : W.C.Ob}
    {p : Nat.Primes} {d K : ℝ} {A B : Box}

private theorem preserves_right (b : W.Neutral Z) :
    PreservesRF Z.tensorRight (W.r Z) where
  nonneg := W.r_nonneg Z
  bundle a := a.mul b.bundle
  neutral a := a.mul b
  r U := W.r_mul U Z
  d U := by
    change W.d (U * Z) = _
    rw [W.d_mul' _ b.bundle, b.eq, mul_zero, zero_add]
  degKer {U} f s a := by
    change W.deg (U * Z) (W.η.arr (f * Z.id)).ker = _
    rw [W.η.arr_mulT, W.η.arr_idT, ker_mul_id, (a.reg_ker s).deg_mul_full b.bundle,
      b.eq, mul_zero, zero_add]
  red p d U := ((W.place p).red_mul d U Z).symm
  redArr p d f := ((W.place p).redArr_mul d f Z.id).symm
  sharp h := h.mul_id b.bundle

private theorem preserves_left (b : W.Neutral Z) :
    PreservesRF Z.tensorLeft (W.r Z) where
  nonneg := W.r_nonneg Z
  bundle a := b.bundle.mul a
  neutral a := b.mul a
  r U := (W.r_mul Z U).trans (mul_comm ..)
  d U := by
    change W.d (Z * U) = _
    rw [W.d_mul b.bundle, b.eq, zero_mul, add_zero, mul_comm]
  degKer {U} f s a := by
    change W.deg (Z * U) (W.η.arr (Z.id * f)).ker = _
    rw [W.η.arr_mulT, W.η.arr_idT, ker_id_mul, (a.reg_ker s).deg_full_mul b.bundle,
      b.eq, zero_mul, add_zero, mul_comm]
  red p d U := ((W.place p).mul_red d Z U).symm
  redArr p d f := ((W.place p).mul_redArr d Z.id f).symm
  sharp h := h.id_mul b.bundle

theorem WeakRF.right (h : F.WeakRF P) (b : W.Neutral Z) : (F.right Z).WeakRF P :=
  (preserves_right b).weakRF h

theorem IsRF.right (h : F.IsRF P) (b : W.Neutral Z) : (F.right Z).IsRF P :=
  (preserves_right b).isRF h

theorem WeakRF.cross_right (h : F.WeakRF P) (b : W.Neutral Z)
    (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A) (w : ℝ) :
    (F.right Z).cross p d B A w = F.cross p d B A w * Z.id :=
  (preserves_right b).cross h hp hd x w

omit [W.Here] in
theorem ρ_right (F : W.C.RF) (Z : W.C.Ob) :
    (F.right Z).ρ = F.ρ * W.r Z :=
  W.r_mul ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
