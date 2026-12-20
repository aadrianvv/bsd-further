/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Slice biproduct API

Compatibility with pushing/pulling cuts, universal property for
`Slice.Over`, comparisons, and construction.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice

variable {C : Sheet} {ι : Type*} [Finite ι]
  {f : ι → C.Slice} {g h : C.Slice} {a b : C.Stack ι}
  {x y : C.Arr}

namespace Bundle
variable (hb : Bundle f g a b)
include hb

theorem lo : g.lo = a.box (fun i => (f i).lo) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.host ▸ hb.total.lo_le)).mpr fun i => (hb.pr i).span.lo
  · exact a.box_le_iff.mpr fun i => (hb.inc i).span.lo

theorem hi : g.hi = a.box (fun i => (f i).hi) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.host ▸ hb.total.hi_le)).mpr fun i => (hb.pr i).span.hi
  · exact a.box_le_iff.mpr fun i => (hb.inc i).span.hi

theorem over_of_pr (hh : h.Valid)
    (hx : x :ₒ h.host ⟶ a.total) (hy : y :ₒ h.obj ⟶ b.total)
    (he : ∀ i, h.Over (f i) (a.pr i ⊚ x) (b.pr i ⊚ y)) :
    h.Over g x y := by
  have hm (U) : x.map U ≤ a.total.full := hx.tgt ▸ x.map_le_full U
  have hs : h.Span g x := by
    refine ⟨hh, hb.total, hb.host ▸ hx, ?_, ?_⟩
    · rw [hb.lo, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).span.lo
    · rw [hb.hi, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).span.hi
  rw [← b.pr_ext (hb.obj ▸ hs.over.obj) hy (fun i =>
    ((hb.pr i).comp hs.over).unique (he i))]
  exact hs.over

theorem over_lift (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, h.Over (f i) (x i) (y i)) :
    h.Over g (a.lift h.host x) (b.lift h.obj y) := by
  apply hb.over_of_pr hh (a.lift_on ..) (b.lift_on ..)
  intro i
  rw [Stack.pr_lift, Stack.pr_lift]
  · exact he i
  · exact fun j => hb.obj_part j ▸ (he j).obj
  · exact fun j => hb.host_part j ▸ (he j).arr

end Bundle

theorem bundleWith_spec {m : C.Stack ι} (hf : ∀ i, (f i).Valid)
    (ha : ∀ i, a.part i = (f i).host) (hb : ∀ i, b.part i = (f i).obj)
    (hm : ∀ i, m.part i = (f i).mid) : Bundle f (bundleWith f a b m) a b := by
  have hi j : (f j).i :ₒ m.part j ⟶ a.part j := by
    rw [ha, hm]
    exact (hf j).i
  have hp j : (f j).p :ₒ m.part j ⟶ b.part j := by
    rw [hb, hm]
    exact (hf j).p
  have hv : (bundleWith f a b m).Valid :=
    ⟨m.diag_on .., m.diag_on .., (m.mono_diag_iff a hi).mpr fun j => (hf j).mono,
      (m.epi_diag_iff b hp).mpr fun j => (hf j).epi⟩
  refine ⟨hf, hv, rfl, rfl, ha, hb, fun j => ?_, fun j => ?_⟩
  · refine ⟨hf j, hv, ?_, ?_, m.inc j, ?_,
      (m.diag_inc a hi j).symm, (m.diag_inc b hp j).symm⟩ <;>
      simp [bundleWith, ha, hb, hm]
  · refine ⟨hv, hf j, ?_, ?_, m.pr j, ?_,
      m.pr_diag a hi j, m.pr_diag b hp j⟩ <;>
      simp [bundleWith, ha, hb, hm]

theorem bundle_spec (hf : ∀ i, (f i).Valid)
    (ha : ∀ i, a.part i = (f i).host) (hb : ∀ i, b.part i = (f i).obj) :
    Bundle f (bundle f a b) a b :=
  bundleWith_spec hf ha hb fun _ => rfl

variable (f a b)

@[simp] theorem bundle_host : (bundle f a b).host = a.total := rfl
@[simp] theorem bundle_obj : (bundle f a b).obj = b.total := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
