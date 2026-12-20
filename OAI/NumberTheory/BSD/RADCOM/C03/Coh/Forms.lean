/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Codomain

/-!
# Lattice of forms

In the strict category, forms are simply bundles, and their order
is `W.Below`. Commensurability (`W.Comm`) is rationality of the
generic identity, or equivalently existence of a common subform.

Meets and joins exist for commensurable forms, as domain and codomain
of the identity between them. Degree is a strictly increasing valuation
on each lattice component, inducing metric `W.formDist`.

We work unpacked throughout.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r,Coh.r,h.eta]

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := a.below.comm

private theorem inv_id {S : Sheet} [S.Ab] (Z : S.Ob) : Z.id.inv = Z.id :=
  Z.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)

namespace Comm

variable (h : W.Comm A B)
include h

theorem symm : W.Comm B A := by
  have k := h.inv (by wt)
  rw [inv_id, h.eta] at k
  exact ⟨k⟩

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_le_iff : W.formGap A B ≤ 0 ↔ W.Below A B :=
  h.pole_le_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

end Comm

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B :=
  h.comm.symm.trans k.comm

/-! ## Meets and joins -/

namespace Comm

variable (h : W.Comm A B)
include h

private theorem glb :
    let M := W.domain A B (W.η.ob A).id
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M) := by
  have b := h.toRational.below
  refine ⟨b, ⟨?_⟩, fun D d e => (h.integral_iff d).mp ?_⟩
  · rw [b.eta]
    exact h.toRational.integral
  · rw [← d.eta]
    exact e.toIntegral

private theorem lub :
    let M := W.codomain A B (W.η.ob A).id
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D) :=
  ⟨⟨h.integral_codomain⟩, h.below_codomain, fun _ d e =>
    (h.integral_codomain_iff e).mp d.toIntegral⟩

private theorem meet_spec :
    W.Below (W.meet A B) A ∧ W.Below (W.meet A B) B ∧
      (∀ D, W.Below D A → W.Below D B → W.Below D (W.meet A B)) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M)) ⟨_,h.glb⟩

private theorem join_spec :
    W.Below A (W.join A B) ∧ W.Below B (W.join A B) ∧
      (∀ D, W.Below A D → W.Below B D → W.Below (W.join A B) D) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D)) ⟨_,h.lub⟩

theorem meet_left : W.Below (W.meet A B) A := h.meet_spec.1

theorem meet_right : W.Below (W.meet A B) B := h.meet_spec.2.1

theorem join_left : W.Below A (W.join A B) := h.join_spec.1

theorem join_right : W.Below B (W.join A B) := h.join_spec.2.1

end Comm

theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) :=
  (h.comm_right k).meet_spec.2.2 _ h k

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  (h.comm_left k).join_spec.2.2 _ h k

namespace Comm

variable (h : W.Comm A B)
include h

theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  (h.glb.1.meet h.glb.2.1).antisymm (h.glb.2.2 _ h.meet_left h.meet_right)

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  (h.lub.2.2 _ h.join_left h.join_right).antisymm (h.lub.1.join h.lub.2.1)

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) := by
  rw [formGap,h.pole_eq,h.domain_eq]

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [formGap, ← h.codomain_eq, h.d_codomain, add_sub_cancel_left]

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B := by
  rw [h.gap_join, add_sub_cancel]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi := by
  rw [← h.codomain_eq]
  exact h.epi_lift_copair

end Comm

/-! ## Forms in a common ambient form -/

namespace Below

variable (h : W.Below A C) (k : W.Below B C)
include h k

theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  rwₒ [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by wt),
    Arr.comp_copair, j.incl_incl m.join_left, j.incl_incl m.join_right, Arr.im_copair]

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

end Below

namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k

theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

end FullCut

namespace Below

variable (h : W.Below A B)
include h

end Below

/-! ## Changing forms -/

namespace Rational

variable (r : W.Rational A B f)
include r

end Rational

namespace Comm

variable (h : W.Comm A B)
include h

theorem host_iff : W.Host A X ↔ W.Host B X :=
  h.meet_left.host_iff.symm.trans h.meet_right.host_iff

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

variable (x : W.Reg A X)
include x

end Comm
end OAI.NumberTheory.BSD.RADCOM.Coh
