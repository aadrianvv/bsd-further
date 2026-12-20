/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus

/-!
# Saturated slice calculus

Compatibility with plus and tensor. Rectangular cell formulae,
including degree and saturation of L-shapes.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s t : W.C.Slice} {A B : W.C.Ob}

namespace Sat

@[wt] theorem plus (h : W.Sat s) (k : W.Sat t) : W.Sat (s ⊞ t) := by
  refine ⟨h.valid.plus k.valid, h.host.plus k.host, h.obj.plus k.obj, ?_⟩
  rw [h.valid.hi_plus k.valid]
  exact h.hi.box k.hi

theorem eta_plus [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s ⊞ t) = W.η.slice s ⊞ W.η.slice t :=
  W.η.slice_plus h.valid k.valid (by wt) (by wt)

@[wt] theorem mul (h : W.Sat s) (k : W.Sat t) : W.Sat (s * t) := by
  refine ⟨h.valid.mul_flat k.valid h.host.flat k.mid.flat,
    h.host.mul k.host, h.obj.mul k.obj, ?_⟩
  rw [hi_mul]
  exact h.hi.mul k.hi h.host k.host

theorem eta_mul [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s*t) = W.η.slice s * W.η.slice t :=
  W.η.slice_mul h.valid k.valid (by wt) (by wt)

theorem cell_iso (h : W.Sat s) :
    ∃ g, (g :ₒ W.cell s.host (W.η.slice s).lo (W.η.slice s).hi ⟶ s.obj) ∧ g.Iso := by
  obtain ⟨g,o,i⟩ := h.over_slice
  exact ⟨g.inv, ⟨by rwₒ [Arr.src_inv, o.obj.tgt, obj_slice],
    by rwₒ [Arr.tgt_inv, o.obj.src]⟩, i.inv⟩

end Sat

namespace Reg
variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem cell_iso_mul (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, (g :ₒ W.cell (A*B) (X*Y' ⊔ X'*Y) (X'*Y') ⟶ W.cell A X X' * W.cell B Y Y') ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).cell_iso
  rw [p.eta_mul q,hi_mul,p.eta.lo_mul q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

theorem cell_iso_mul_full (x : W.Reg A X) (x' : W.Reg A X') (a : X ≤ X') (b : W.Bundle B) :
    ∃ g, (g :ₒ W.cell (A*B) (X * (W.η.ob B).full) (X' * (W.η.ob B).full) ⟶
      W.cell A X X' * B) ∧ g.Iso := by
  have p := x.slice x' a
  have h := (p.mul b.whole).cell_iso
  rw [p.eta_mul b.whole, eta_whole, hi_mul, p.eta.lo_mul_whole,
    x.eta_lo_slice x' a, x.eta_hi_slice x' a, Ob.hi_whole] at h
  exact h

variable (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
  (a : X ≤ X') (b : Y ≤ Y')
include x x' y y' a b

theorem deg_ells :
    W.deg (A*B) (X*Y' ⊔ X'*Y) =
      W.deg (A*B) (X*Y') + W.deg (A*B) (X'*Y) - W.deg (A*B) (X*Y) := by
  obtain ⟨g,p,i⟩ := x.cell_iso_mul x' y y' a b
  have h := W.d_iso p i
  have l : X*Y' ⊔ X'*Y ≤ X'*Y' := sup_le (mul_le_mul_left a _) (mul_le_mul_right b _)
  rw [((x.mul y').sup (x'.mul y)).d_cell (x'.mul y') l,x'.deg_mul y',
    W.d_mul (x.cell x' a), x.r_cell x' a, x.d_cell x' a, y.r_cell y' b, y.d_cell y' b] at h
  rw [x.deg_mul y', x'.deg_mul y, x.deg_mul y]
  linarith only [h]

omit [W.Strict] in
theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  rw [Cut.mul_inf_mul_cut x.le x'.le y'.le y.le, inf_eq_left.mpr a, inf_eq_right.mpr b]

end Reg

namespace Saturated
variable [W.Strict] {X X' Y Y' : W.C.Cut}
  (x : W.Saturated A X) (x' : W.Saturated A X')
  (y : W.Saturated B Y) (y' : W.Saturated B Y')
  (a : X ≤ X') (b : Y ≤ Y') (ha : W.Bundle A) (hb : W.Bundle B)
include x x' y y' a b ha hb

end Saturated
end OAI.NumberTheory.BSD.RADCOM.Coh
