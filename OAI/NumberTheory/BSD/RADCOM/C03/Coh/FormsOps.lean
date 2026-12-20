/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Forms
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Forms: compatibility with sum, product, transport and intervals
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

namespace Below

theorem join_eq (h : W.Below A C) (k : W.Below B C)
    (le : W.d C ≤ W.d B + W.formGap A B) : W.join A B = C :=
  (h.join k).eq_of_d (by rwa [(h.comm_left k).d_join])

end Below

namespace Comm

variable (h : W.Comm A B)
include h

/-! ## Biproducts -/

section
variable (k : W.Comm C D)
include k

/-! ## Products -/

theorem mul : W.Comm (A * C) (B * D) := by
  constructor
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toRational.mul k.toRational

end

section
variable (c : W.Bundle C)
include c

theorem gap_mul_right :
    W.formGap (A * C) (B * C) = W.formGap A B * W.r C := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul_id c

theorem gap_mul_left :
    W.formGap (C * A) (C * B) = W.r C * W.formGap A B := by
  rw [formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_id_mul c

theorem join_mul :
    W.join (A * C) (B * C) = W.join A B * C := by
  apply (h.join_left.mul c.below).join_eq (h.join_right.mul c.below)
  rw [W.d_mul h.join_left.right, W.d_mul h.right, h.join_right.r, h.d_join, h.gap_mul_right c]
  exact le_of_eq (by ring)

theorem mul_join :
    W.join (C * A) (C * B) = C * W.join A B := by
  apply (c.below.mul h.join_left).join_eq (c.below.mul h.join_right)
  rw [W.d_mul c, W.d_mul c, h.join_right.r, h.d_join, h.gap_mul_left c]
  exact le_of_eq (by ring)

end
end Comm

/-! ## Transport -/

namespace Isom
variable (i : W.Isom A B f)
include i

variable (j : W.Isom C D f)
include j

variable (h : W.Comm A C)
include h

end Isom

/-! ## Pre and post on forms -/

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre : W.Comm (W.pre A X) (W.pre B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.pre m).comm_right (h.meet_right.pre m)

end Comm

theorem Reg.below_pre (x : W.Reg A X) :
    W.Below B (W.pre A X) ↔ W.Integral B A ((W.η.ob A).incl X) := by
  refine ⟨fun b => x.integral_incl.shrink b, fun i => ⟨?_⟩⟩
  rw [← x.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

namespace Comm

variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre_meet :
    W.pre (W.meet A B) X = W.meet (W.pre A X) (W.pre B X) := by
  have m := h.meet_left.reg_iff.mpr x
  apply ((h.meet_left.pre m).meet (h.meet_right.pre m)).antisymm
  rw [m.below_pre,h.integral_meet]
  constructor
  · rw [h.meet_left.eta, ← x.below_pre]; exact (h.pre x).meet_left
  · rw [h.meet_right.eta, ← (h.reg_iff.mp x).below_pre]; exact (h.pre x).meet_right

theorem deg_meet : W.deg (W.meet A B) X = W.deg A X - W.formGap (W.pre A X) (W.pre B X) := by
  rw [← (h.meet_left.reg_iff.mpr x).d_pre, h.pre_meet x, (h.pre x).d_meet, x.d_pre]

/-- Degree is supermodular in forms too. -/
theorem deg_supermod :
    W.deg A X + W.deg B X ≤ W.deg (W.meet A B) X + W.deg (W.join A B) X := by
  have y := h.reg_iff.mp x
  have le := ((h.join_left.pre x).join (h.join_right.pre y)).d_le
  rw [(h.pre x).d_join, y.d_pre, (h.join_left.reg_iff.mp x).d_pre] at le
  rw [h.deg_meet x]
  linarith

end Comm
end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {A B C : W.C.Ob} {f : W.G.Arr} {U : W.C.Cut}

theorem cut_im_incl (h : W.Below A B) :
    F.c.cut (W.incl A B).im = (V.incl (F.c.ob A) (F.c.ob B)).im := by
  rw [F.c.cut_imT,F.arr_incl h]

theorem cut_bandCut (h : W.Below A B) (k : W.Below C B) :
    F.c.cut (W.bandCut A B C) = V.bandCut (F.c.ob A) (F.c.ob B) (F.c.ob C) := by
  rwₒ [bandCut,F.c.cut_mapT,F.arr_bandProj h,F.cut_im_incl k,bandCut]

end OAI.NumberTheory.BSD.RADCOM.Coh.Map
