/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Lifted
public import OAI.NumberTheory.RankCircuits.VF.Ypt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Backpost.Wrap

open Square Igneous NSA Growth ScaleSeq HX HX.Obj VF

set_option synthInstance.maxSize 4096

/-- High to main slots. -/
def main {s : Slot} (hs : s.Good gS) : Wrap hiSlot s :=
  ⟨by trop,by trop,by trop⟩

variable [PlaceAPI]
variable {s t : Slot} (h : Wrap s t) {z : Archive} {o : Output z}

theorem y_mail (d : Dawn o) (gs : s.Good pin) (gt : t.Good pin) (ws : Wide s.mu) :
    h.mail z (o.Ypt s) = o.Ypt t := by
  apply (h.postage z).matches_mail (d.YptK gs ws) (d.Ypt t)
  · intro r i
    have w : Sized h.width := by trop [h.bounds]
    have p := d.vx ws.sized w _ ((h.run z).pass i) r
    have e : ((h.postage z).stamp i).image ((o.K s.mu).cut r) ⊆ₐ[pin] (o.Y t).cut r := by
      rw [show (h.postage z).stamp i = h.stamp z i from rfl,stamp, Hom.image_comp]
      have k := d.ev gt w r
      rw [Hom.image_leAt] at k ⊢
      exact LeAt.trans p k
    unfold Chart.Tiny Chart.rel
    rw [z.unit_stageView h.src]
    rtrop [e.tiny]
  · intro r
    rw [z.unit_stageView h.src,z.unit_stageView h.tgt]
    exact d.lengthK gt ws r

theorem main_link (d : Dawn o) (gs : s.Good gS) :
    ((main gs).tube z).Link (o.Ypt hiSlot) (o.Ypt s) :=
  ⟨(main gs).y_mail d (by trop) (by trop) (by trop),rfl⟩

end OAI.NumberTheory.RankCircuits.Backpost.Wrap
