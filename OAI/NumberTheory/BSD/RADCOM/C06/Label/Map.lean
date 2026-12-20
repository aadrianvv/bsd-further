/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Link

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

variable (F)

section Continuous
variable [Nonempty α]

lemma label_eq {M : Label (F.ob X).End α} (h : ∀ s, M.proj s = F.arr (L.proj s)) :
    F.label L = M := by
  have eq : ∀ s, (F.label L).proj s = F.arr (L.proj s) :=
    Label.pick_spec (p := fun J ↦ ∀ s, J.proj s = F.arr (L.proj s)) ⟨M, h⟩
  exact Label.ext_proj' fun s ↦ (eq s).trans (h s).symm

lemma label_eq_post_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) : F.label L = L.post (F.mapEnd dx) :=
  F.label_eq fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s)

lemma proj_label_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) (s) :
    (F.label L).proj s = F.arr (L.proj s) := by
  rw [F.label_eq_post_of_continuous dx hc]
  exact congrArg Ob.Hom.arr (L.event_post hc s)

end Continuous

variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (dx : F.Dom X) (dx' : F.Dom X') : Isometry (F.hom dx dx') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact F.len_arr (by wt) (by wt)

lemma isometry_mapEnd (dx : F.Dom X) : Isometry (F.mapEnd dx) := F.isometry_hom dx dx

variable [Nonempty α] (dx : F.Dom X)
include dx
section
variable (L : Label X.End α)

lemma proj_label (s) : (F.label L).proj s = F.arr (L.proj s) :=
  F.proj_label_of_continuous dx (F.isometry_mapEnd dx).continuous L s

lemma link_mapsLabel : (F.link X).MapsLabel L (F.label L) where
  src := F.src_link dx
  tgt := F.tgt_link dx
  proj s := by rw [F.proj_label dx, F.link_arr (L.on_proj s) dx dx]

end

omit dx
variable {F}

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
