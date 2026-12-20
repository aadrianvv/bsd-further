/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Window
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Band
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd

/-!
# Lattices and modifications at one place

`Lat` (bounded between two shifts) is an equivalence on bundles.
`Bound l u A B` specifies a window containing the lattice `B` at `A`.
At the end of this file, the order correspondence with cuts of the
window (`latticeOf`, `latticeCut`) and its specialization `[-h,0]`
(`modif`, `modifCut`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

-- As throughout, use categories in normal form.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place) {A B C D : W.C.Ob}
  {l u l' u' : ℝ}

@[wt] theorem bound_shift (a : W.Bundle A) (t) :
    v.Bound t t A (v.shift t A) :=
  ⟨le_rfl, a, (a.shift v t).below, (a.shift v t).below⟩

namespace Bound

variable {v} (b : v.Bound l u A B)
include b

theorem left : W.Bundle A := b.bundle

theorem right : W.Bundle B := b.hi.left

theorem eta : W.η.ob B = W.η.ob A := by
  rw [b.hi.eta, eta_shift]

theorem r : W.r B = W.r A :=
  congrArg Ob.rk b.eta

theorem lat : v.Lat A B := ⟨l, u, b⟩

attribute [wt_fwd] le bundle lo hi

theorem widen (p : l' ≤ l) (q : u ≤ u') : v.Bound l' u' A B :=
  ⟨p.trans (b.le.trans q), b.bundle, (v.shift_mono p b.bundle).trans b.lo,
    b.hi.trans (v.shift_mono q b.bundle)⟩

theorem trans (d : v.Bound l' u' B C) :
    v.Bound (l+l') (u+u') A C where
  le := add_le_add b.le d.le
  bundle := b.bundle
  lo := by rw [add_comm, shift_add]; exact (b.lo.shift v l').trans d.lo
  hi := by rw [add_comm, shift_add]; exact d.hi.trans (b.hi.shift v u')

theorem mul (d : v.Bound l' u' C D) :
    v.Bound (l+l') (u+u') (A * C) (B * D) where
  le := add_le_add b.le d.le
  bundle := b.bundle.mul d.bundle
  lo := by rw [← shift_mul_shift]; exact b.lo.mul d.lo
  hi := by rw [← shift_mul_shift]; exact b.hi.mul d.hi

theorem tag (r) : v.Bound l u (A.tag r) (B.tag r) where
  le := b.le
  bundle := b.bundle.tag _
  lo := by rw [shift_tag]; exact b.lo.tag _
  hi := by rw [shift_tag]; exact b.hi.tag _

end Bound

namespace Lat

variable {v} (b : v.Lat A B)
include b

@[wt_fwd] theorem left : W.Bundle A := by obtain ⟨_,_,h⟩ := b; exact h.left
@[wt_fwd] theorem right : W.Bundle B := by obtain ⟨_,_,h⟩ := b; exact h.right

theorem eta : W.η.ob B = W.η.ob A := by obtain ⟨_,_,h⟩ := b; exact h.eta

theorem r : W.r B = W.r A := congrArg Ob.rk b.eta

theorem trans (c : v.Lat B C) : v.Lat A C := by
  obtain ⟨_,_,h⟩ := b
  obtain ⟨_,_,k⟩ := c
  exact (h.trans k).lat

theorem common (d : v.Lat C D) :
    ∃ l u, v.Bound l u A B ∧ v.Bound l u C D := by
  obtain ⟨l,u,h⟩ := b
  obtain ⟨l',u',k⟩ := d
  exact ⟨min l l', max u u', h.widen (min_le_left ..) (le_max_left ..),
    k.widen (min_le_right ..) (le_max_right ..)⟩

end Lat

/-! ## Modification by a cut -/

variable {h : ℝ} {U V : W.C.Cut}

theorem modifCut_mul (h) (b : W.Below B A) (d : W.Below D C) :
    v.modifCut h (A * C) (B * D) = v.modifCut h A B * v.modifCut h C D := by
  unfold modifCut
  rwₒ [b.incl_mul d, im_mul, ← reduce_mul_reduce, map_mul_cut]

theorem modif_shift (h) (w : W.Place) (t) (A U) :
    v.modif h (w.shift t A) (w.shiftCut t U) = w.shift t (v.modif h A U) := by
  unfold modif
  rwₒ [reduce_shift, shift_sub, shiftCut_comap]

section
variable (p : 0 ≤ h) (a : W.Bundle A)
include p a

theorem modif_eq_bandForm (U) :
    v.modif h A U = W.bandForm (v.shift (-h) A) A U := by
  rw [modif, v.reduce_eq_bandProj p a, bandForm]

theorem modifCut_eq_bandCut (B) :
    v.modifCut h A B = W.bandCut (v.shift (-h) A) A B := by
  rw [modifCut, v.reduce_eq_bandProj p a, bandCut]

theorem fullCut_modif (U) :
    W.FullCut A ((v.reduce h A).comap U) := by
  rw [v.reduce_eq_bandProj p a]
  exact (v.below_incoming p a).fullCut_band _

theorem im_modif (U) :
    (W.incl (v.modif h A U) A).im = (v.reduce h A).comap U :=
  (v.fullCut_modif p a U).im_incl

theorem modif_below (U) :
    W.Below (v.modif h A U) A :=
  (v.fullCut_modif p a U).below

theorem below_modif (U) :
    W.Below (v.shift (-h) A) (v.modif h A U) := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_left _

theorem bound_modif (U) :
    v.Bound (-h) 0 A (v.modif h A U) :=
  ⟨neg_nonpos.mpr p, a, v.below_modif p a U, by
    rw [shift_zero]; exact v.modif_below p a U⟩

@[wt] theorem bundle_modif (U) : W.Bundle (v.modif h A U) :=
  (v.modif_below p a U).left

theorem modifCut_modif (u : U ≤ (v.red h A).full) :
    v.modifCut h A (v.modif h A U) = U := by
  rwₒ [modifCut, v.im_modif p a, (v.epi_reduce h A).map_comap]

theorem d_modif (u : U ≤ (v.red h A).full) :
    W.d (v.modif h A U) = W.d (v.shift (-h) A) + W.charge U := by
  rw [v.modif_eq_bandForm p a]
  rw [v.red_eq_band p a] at u
  exact (v.below_incoming p a).d_bandForm u

end

theorem below_modif_iff (p : 0 ≤ h) (b : W.Below B A) (U) :
    W.Below B (v.modif h A U) ↔ v.modifCut h A B ≤ U := by
  rwₒ [b.below_iff (v.modif_below p b.right U), v.im_modif p b.right, modifCut,
    map_le_iff_le_comap]

theorem modif_modifCut (p : 0 ≤ h)
    (lo : W.Below (v.shift (-h) A) B) (hi : W.Below B A) :
    v.modif h A (v.modifCut h A B) = B := by
  rw [v.modif_eq_bandForm p hi.right, v.modifCut_eq_bandCut p hi.right]
  exact lo.bandForm_bandCut hi

/-! ## Modification and arrows -/

theorem integral_modif_iff {g} (p : 0 ≤ h) (i : W.Integral A B g)
    (u : U ≤ (v.red h A).full) (V) :
    W.Integral (v.modif h A U) (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).map U ≤ V := by
  unfold modif
  rwₒ [(v.fullCut_modif p i.left U).integral_iff (v.fullCut_modif p i.right V) i,
    ← map_le_iff_le_comap, ← v.map_redArr_reduce h (W.lift_on ..),
    (v.epi_reduce h A).map_comap]

theorem modif_mul_le (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    W.Below (v.modif h A U * v.modif h B V) (v.modif h (A * B) (U * V)) := by
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  rw [v.below_modif_iff p (i.mul j), v.modifCut_mul h i j,
      v.modifCut_modif p a u, v.modifCut_modif p b w]

theorem modifCut_mul_full (h) (c : W.Below C A) (b : W.Bundle B) :
    v.modifCut h (A * B) (C * B) = v.modifCut h A C * B.full := by
  unfold modifCut
  rwₒ [c.incl_mul b.below, W.incl_self b, im_mul, im_id, reduce_mul, map_mul_id]

theorem modifCut_full_mul (h) (a : W.Bundle A) (d : W.Below D B) :
    v.modifCut h (A * B) (A * D) = A.full * v.modifCut h B D := by
  unfold modifCut
  rwₒ [a.below.incl_mul d, W.incl_self a, im_mul, im_id, mul_reduce, map_id_mul]

theorem modif_mul_full (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) :
    v.modif h (A * B) (U * B.full) = v.modif h A U * B := by
  have lo : W.Below (v.shift (-h) (A * B)) (v.modif h A U * B) := by
    rw [shift_mul]
    exact (v.below_modif p a U).mul b.below
  have i := v.modif_below p a U
  have eq := v.modif_modifCut p lo (i.mul b.below)
  rwa [v.modifCut_mul_full h i b, v.modifCut_modif p a u] at eq

theorem modif_full_mul (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.modif h (A * B) (A.full * U) = A * v.modif h B U := by
  have lo : W.Below (v.shift (-h) (A * B)) (A * v.modif h B U) := by
    rw [mul_shift]
    exact a.below.mul (v.below_modif p b U)
  have i := v.modif_below p b U
  have eq := v.modif_modifCut p lo (a.below.mul i)
  rwa [v.modifCut_full_mul h a i, v.modifCut_modif p b u] at eq

theorem modif_down {k} (p : 0 ≤ h) (le : h ≤ k) (A U) :
    v.modif k A ((v.down k h A).comap U) = v.modif h A U := by
  unfold modif
  rwₒ [← comap_comp, v.down_reduce p le]

/-! ## Modification in a window -/

section
variable (l u)

@[wt] theorem latticeCut_le (A B) :
    v.latticeCut l u A B ≤ (v.win l u A).full := by unfold latticeCut; wt

theorem latticeOf_eq_modif (A U) :
    v.latticeOf l u A U = v.modif (u-l) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_reduce, modif]

theorem latticeCut_eq_modifCut (A B) :
    v.latticeCut l u A B = v.modifCut (u-l) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_reduce, modifCut]

theorem shift_latticeOf (t) (A U) :
    v.shift t (v.latticeOf l u A U) = v.latticeOf (l+t) (u+t) A (v.shiftCut t U) := by
  rw [latticeOf_eq_modif, ← modif_shift, latticeOf_eq_modif,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]

end

theorem latticeOf_neg_zero (h A U) : v.latticeOf (-h) 0 A U = v.modif h A U := by
  simp [latticeOf_eq_modif]

theorem latticeCut_neg_zero (h A B) : v.latticeCut (-h) 0 A B = v.modifCut h A B := by
  simp [latticeCut_eq_modifCut]

section
variable (p : l ≤ u) (a : W.Bundle A)
include p a

theorem latticeOf_eq_bandForm (U) :
    v.latticeOf l u A U = W.bandForm (v.shift l A) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_bandProj v p a, bandForm]

theorem latticeCut_eq_bandCut (B) :
    v.latticeCut l u A B = W.bandCut (v.shift l A) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_bandProj v p a, bandCut]

@[wt] theorem bound_latticeOf (U) :
    v.Bound l u A (v.latticeOf l u A U) := by
  have b := v.shift_mono p a
  rw [v.latticeOf_eq_bandForm p a]
  exact ⟨p,a,b.bandForm_left _, b.bandForm_right _⟩

theorem latticeCut_latticeOf (s : U ≤ (v.win l u A).full) :
    v.latticeCut l u A (v.latticeOf l u A U) = U := by
  rw [latticeCut_eq_modifCut, latticeOf_eq_modif]
  rw [win_eq_red] at s
  exact v.modifCut_modif (sub_nonneg.mpr p) (a.shift v _) s

theorem im_latticeOf (U) :
    (W.incl (v.latticeOf l u A U) (v.shift u A)).im = (v.winProj l u A).comap U := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).im_bandForm, v.winProj_eq_bandProj p a]

theorem d_latticeOf (s : U ≤ (v.win l u A).full) :
    W.d (v.latticeOf l u A U) = W.d (v.shift l A) + W.charge U := by
  rw [v.latticeOf_eq_bandForm p a]
  rw [v.win_eq_band p a] at s
  exact (v.shift_mono p a).d_bandForm s

theorem latticeOf_mono (d : U ≤ V) :
    W.Below (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  rw [v.latticeOf_eq_bandForm p a, v.latticeOf_eq_bandForm p a]
  exact (v.shift_mono p a).bandForm_mono d

theorem latticeOf_bot : v.latticeOf l u A ⊥ = v.shift l A := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).bandForm_bot]

theorem latticeOf_full : v.latticeOf l u A (v.win l u A).full = v.shift u A := by
  rw [v.latticeOf_eq_bandForm p a, v.win_eq_band p a, (v.shift_mono p a).bandForm_full]

end

namespace Bound

variable {v} (b : v.Bound l u A B)
include b

theorem latticeOf_latticeCut : v.latticeOf l u A (v.latticeCut l u A B) = B := by
  rw [v.latticeOf_eq_bandForm b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.lo.bandForm_bandCut b.hi

theorem comap_latticeCut :
    (v.winProj l u A).comap (v.latticeCut l u A B) = (W.incl B (v.shift u A)).im := by
  rw [← v.im_latticeOf b.le b.bundle, b.latticeOf_latticeCut]

theorem charge_latticeCut :
    W.charge (v.latticeCut l u A B) = W.d B - W.d (v.shift l A) := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, b.lo.charge_bandCut b.hi]

theorem latticeCut_inj (c : v.Bound l u A C) :
    v.latticeCut l u A B = v.latticeCut l u A C ↔ B = C :=
  ⟨fun e => by rw [← b.latticeOf_latticeCut, e, c.latticeOf_latticeCut], congrArg _⟩

end Bound

theorem integral_latticeOf_iff {g} (p : l ≤ u) (i : W.Integral A B g)
    (s : U ≤ (v.win l u A).full) (V) :
    W.Integral (v.latticeOf l u A U) (v.latticeOf l u B V) g ↔
      (v.winArr l u (W.lift A B g)).map U ≤ V := by
  rw [win_eq_red] at s
  rw [latticeOf_eq_modif, latticeOf_eq_modif,
      v.integral_modif_iff (sub_nonneg.mpr p) (i.shift v u) s,
      lift_shift, winArr_eq_redArr]

theorem latticeOf_winDown {m} (p : l ≤ m) (q : m ≤ u) (A U) :
    v.latticeOf l u A ((v.winDown l m u A).comap U) = v.latticeOf m u A U := by
  rw [latticeOf_eq_modif, winDown_eq_down, latticeOf_eq_modif]
  exact v.modif_down (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winUp_latticeCut {m} (q : m ≤ u) (b : W.Below B (v.shift m A)) (l) :
    (v.winUp l m u A).map (v.latticeCut l m A B) = v.latticeCut l u A B := by
  have a := (v.bundle_shift m).mp b.right
  rwₒ [latticeCut, ← map_comp, winUp_winProj, v.step_eq_incl q a,
       map_comp, b.im_trans (v.shift_mono q a), latticeCut]

theorem latticeOf_winUp {m} (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
    (s : U ≤ (v.win l m A).full) :
    v.latticeOf l u A ((v.winUp l m u A).map U) = v.latticeOf l m A U := by
  have b := v.bound_latticeOf p a U
  have t := v.winUp_latticeCut q b.hi l
  rw [v.latticeCut_latticeOf p a s] at t
  rw [t, (b.widen le_rfl q).latticeOf_latticeCut]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
