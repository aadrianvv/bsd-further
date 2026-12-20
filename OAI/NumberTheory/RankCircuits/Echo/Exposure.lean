/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Trim
public import OAI.NumberTheory.RankCircuits.Assembly.BarSlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture

variable (r : Aperture) (z : Station) (s : Slot)

/-- Panel exposure. -/
def plate (F : (z.V r.w).Flag) : (r.chamber z).Flag :=
  (r.panel_surj z).push ((z.sec r.w).dy r.p F)

def plateCut (U : (z.V r.w).Sub) :=
  (r.panel z).image ((z.sec r.w).red r.p U)

open Classical in
/-- Shutter exposure. -/
def φ (F : (z.X s).Flag) : (r.chamber z).Flag :=
  if h : r.Fits z s then h.shutter_surj.push (z.dyHome s r.p .canon F) else 0

def φCut (U : (z.X s).Sub) :=
  (r.shutter z s).image (z.paint s r.p .canon U)

@[legal] theorem legal_φ : Legal (fun r => φ r z) := by unfold φ; legal

variable {r z s}

theorem OK.cut_plate (h : r.OK z) (F t) :
    (r.plate z F).cut t = r.plateCut z (F.cut t) := by
  rw [plate, Hom.Surjective.cut_push, (z.sec r.w).cut_dy h.has, plateCut]

theorem Fits.cut_φ (h : r.Fits z s) (F t) :
    (r.φ z s F).cut t = r.φCut z s (F.cut t) := by
  rw [φ, dite_eq_left h, Hom.Surjective.cut_push, z.cut_dyHome _ h.ok.has, φCut]

def OK.plateMap (h : r.OK z) : CutMap (z.V r.w) (r.chamber z) :=
  (r.panel_surj z).cutMap.comp ((z.sec r.w).dye h.has)

def Fits.φMap (h : r.Fits z s) : CutMap (z.X s) (r.chamber z) :=
  h.shutter_surj.cutMap.comp ((z.home s .canon).dye h.ok.has)

theorem OK.plate_eq (h : r.OK z) : r.plate z = h.plateMap.map := by
  funext F; ext1 t; exact h.cut_plate F t

theorem Fits.φ_eq (h : r.Fits z s) : r.φ z s = h.φMap.map := by
  funext F; ext1 t; exact h.cut_φ F t

variable {w h : ℝˢ}

theorem CanTrim.trim_φCut (t : r.CanTrim z w h) (f : r.Fits z s) (U) :
    (r.trim z w h).image (r.φCut z s U) = (r.crop w h).φCut z s U := by
  rw [φCut, φCut, ←Hom.image_comp, t.trim_shutter f]

theorem CanTrim.trim_φ (t : r.CanTrim z w h) (f : r.Fits z s) (F) :
    t.trim_surj.push (r.φ z s F) = (r.crop w h).φ z s F := by
  ext1
  rw [Hom.Surjective.cut_push, f.cut_φ, (t.crop_fits f).cut_φ, t.trim_φCut f]

variable {a : z.G.R}

namespace OK
variable (u : r.OK z) (ha : r.depth z ≤ a)
include u ha

def panelBar (_u : r.OK z) (ha : r.depth z ≤ a) :
    (z.Vy r.w r.p).bar a ⟶ₕ r.chamber z :=
  (r.panel z).barDesc ((Obj.rollIm_anti _ ha).trans (r.panel_roll z))

theorem panelBar_toBar :
    (u.panelBar ha).comp ((z.Vy r.w r.p).toBar a) = r.panel z := by
  ext; simp [panelBar]

end OK

namespace Fits
variable (u : r.Fits z s) (ha : r.depth z ≤ a)
include u ha

def shutterBar (u : r.Fits z s) (ha : r.depth z ≤ a) :
    (z.Y s r.p .canon).bar a ⟶ₕ r.chamber z :=
  (r.shutter z s).barDesc ((Obj.rollIm_anti _ ha).trans u.shutter_roll)

theorem shutterBar_toBar :
    (u.shutterBar ha).comp ((z.Y s r.p .canon).toBar a) = r.shutter z s := by
  ext; simp [shutterBar]

theorem shutterBar_surj : (u.shutterBar ha).Surjective := by
  apply epi_outer (f := (z.Y s r.p .canon).toBar a)
  rw [u.shutterBar_toBar ha]
  exact u.shutter_surj

end Fits

namespace Fits
variable (u : r.Fits z s)

theorem shutterBar_image (ha : r.depth z ≤ a) (U) :
    (u.shutterBar ha).image ((z.home s .canon).barRed r.p a U) = r.φCut z s U := by
  rw [Curve.Bundle.barRed, ←Hom.image_comp, u.shutterBar_toBar]
  rfl

theorem shutterBar_push (ha : r.depth z ≤ a) (F) :
    (u.shutterBar_surj ha).push ((z.home s .canon).barDy r.p a F) = r.φ z s F := by
  ext1
  rw [Hom.Surjective.cut_push, (z.home s .canon).cut_barDy _ _ u.ok.has, u.cut_φ, u.shutterBar_image]

include u

theorem φCut_leak (U V) :
    (r.φCut z s U).leak (r.φCut z s V) ≤ r.depth z * U.leak V := by
  rw [←u.shutterBar_image le_rfl, ←u.shutterBar_image le_rfl]
  exact (Hom.leak_image_le ..).trans
    (((z.home s .canon).barDye_homothetic u.ok.has (r.depth_nonneg z) (r.depth_le z)).leak _ _)

theorem φ_over (F G) : (r.φ z s F).over (r.φ z s G) ≤ r.depth z * F.over G := by
  layer t
  rw [u.cut_φ, u.cut_φ]
  exact u.φCut_leak _ _

end Fits

end Aperture
end OAI.NumberTheory.RankCircuits.Square
