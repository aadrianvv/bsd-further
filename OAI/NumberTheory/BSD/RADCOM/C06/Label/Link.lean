/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Post
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

namespace Link

variable {l l' : F.Link}

namespace MapsLabel

lemma same (h : l.MapsLabel L M) (h' : l.MapsLabel L M') : M.Same M' :=
  ⟨h.tgt.symm.trans h'.tgt, fun s ↦ (h.proj s).symm.trans (h'.proj s)⟩

lemma congr (h : l.MapsLabel L M) (hL : L.Same L') (hM : M.Same M') :
    l.MapsLabel L' M' := by
  induction hL using Label.Same.recRefl
  induction hM using Label.Same.recRefl
  exact h

lemma eq_post {L : Label l.src.End α} {M : Label l.tgt.End α}
    (h : l.MapsLabel L M) : M = L.post l.mapEnd :=
  Eq.symm <| Label.post_eq fun s ↦ Ob.Hom.ext (h.proj s).symm

variable {K : Label X.End β} {N : Label Y.End β}

variable [F.PP] {u : C.Cut}

lemma cut (h : l.MapsLabel L M) (s) : l.cut (L.cut s) = M.cut s := by
  obtain rfl := h.src
  rw [Label.cut, cut_im l l (L.on_proj _), h.proj, Label.im_proj]

end MapsLabel

variable (l)

lemma mapsLabel_post_of_continuous (hc : Continuous l.mapEnd) (L : Label l.src.End α) :
    l.MapsLabel L (L.post l.mapEnd) :=
  ⟨rfl, rfl, fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s).symm⟩

lemma mapsLabel_of_continuous [Nonempty α] (hc : Continuous l.mapEnd) (hx : l.src = X)
    (L : Label X.End α) : l.MapsLabel L (l.label L) := by
  subst X
  exact Label.pick_spec ⟨_, l.mapsLabel_post_of_continuous hc L⟩

variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (l' : F.Link) : Isometry (l.hom l') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact l.len_arr l' (f - g).on

lemma isometry_mapEnd : Isometry l.mapEnd := l.isometry_hom l

lemma MapsLabel.law {l : F.Link} (h : l.MapsLabel L M) : M.law = L.law := by
  obtain rfl := h.src
  obtain rfl := h.tgt
  rw [h.eq_post, L.law_post l.isometry_mapEnd]

lemma mapsLabel_post (L : Label l.src.End α) : l.MapsLabel L (L.post l.mapEnd) :=
  l.mapsLabel_post_of_continuous l.isometry_mapEnd.continuous L

variable [Nonempty α] (hx : l.src = X) (L : Label X.End α)

lemma mapsLabel (hx : l.src = X) (L : Label X.End α) : l.MapsLabel L (l.label L) :=
  l.mapsLabel_of_continuous l.isometry_mapEnd.continuous hx L

include hx

end Link
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
