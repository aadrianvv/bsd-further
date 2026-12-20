/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TCmp
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-! Shift, reduction and subdivision on links. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable {a b : L.BLink} {x y : L.TLink}
variable {f : ∀ i, (W i).C.Arr} {g : V.C.Arr} {h k s t l m u : ℝ}

section
variable [L.FractionLaws]

end

variable [∀ i, (W i).Strict] [V.Strict]

section
variable [L.BundleLaws]

theorem Lines.arr_step (e : s ≤ t) (a : L.BLink) :
    (p.shift s a).Arr (p.shift t a)
      (fun i => (v i).step s t (a.src i)) (w.step s t a.tgt) :=
  (BLink.Arr.incl (p.line s) (p.line t) rfl (.of_forall fun i => (v i).mono e)).mul
    (BLink.Arr.id a)

theorem Lines.arr_incoming (hh : 0 ≤ h) (a : L.BLink) :
    (p.shift (-h) a).Arr a
      (fun i => (v i).incoming h (a.src i)) (w.incoming h a.tgt) := by
  have k := p.arr_step (neg_nonpos.mpr hh) a
  simpa only [Lines.shift_zero, Place.step, Place.zero, Place.incoming] using k

end

variable [L.FractionLaws]

theorem BLink.Arr.red [L.CutLaws] (hh : 0 ≤ h) (c : a.Arr b f g) :
    (p.red hh a).Arr (p.red hh b)
      (fun i => (v i).redArr h (f i)) (w.redArr h g) :=
  TLink.Arr.square c
    (c.host.mono fun i hi => ⟨(v i).redArr_on h hi, (v i).redArr_reduce h hi⟩)
    (w.redArr_on h c.on) (w.redArr_reduce h c.on)

namespace Lines
section
variable [L.CutLaws]

theorem arr_down (hh : 0 ≤ h) (e : h ≤ k) (a : L.BLink) :
    (p.red (hh.trans e) a).Arr (p.red hh a)
      (fun i => (v i).down k h (a.src i)) (w.down k h a.tgt) := by
  refine TLink.Arr.square (BLink.Arr.id a) (.of_forall fun i =>
    ⟨(v i).down_on hh e _, ?_⟩) (w.down_on hh e _) ?_
  · rw [p_red,p_red,(v i).down_reduce hh e, Sheet.Arr.comp_id ((v i).src_reduce ..)]
  · rw [q_red,q_red,w.down_reduce hh e, Sheet.Arr.comp_id (w.src_reduce ..)]

end

theorem red_mul (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh (a * b) = (p.red hh a).mulRight b :=
  TLink.ext (funext fun i => (v i).red_mul h _ _) (w.red_mul h _ _) rfl
    (funext fun i => (v i).reduce_mul h _ _) (w.reduce_mul h _ _)

theorem red_mul_red (hh : 0 ≤ h) (a b : L.BLink) :
    p.red hh a * p.red hh b = p.red hh (a * b) :=
  TLink.ext (funext fun i => (v i).red_mul_red h _ _) (w.red_mul_red h _ _) rfl
    (funext fun i => (v i).reduce_mul_reduce h _ _) (w.reduce_mul_reduce h _ _)

theorem red_plus [L.CutLaws] (hh : 0 ≤ h) (a b : L.BLink) :
    (p.red hh (a.plus b)).Same ((p.red hh a).plus (p.red hh b)) :=
  TLink.Same.of_pres (.refl _)
    ((a.bundle_src.and b.bundle_src).mono fun i ⟨ha,hb⟩ =>
      (v i).reduce_plus h (ha.live _) (hb.live _))
    (w.reduce_plus h (a.bundle_tgt.live _) (b.bundle_tgt.live _))

end Lines

omit [∀ i, (W i).Strict] [V.Strict]
variable [L.CutLaws]

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
