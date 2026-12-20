/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {X Y Z : C.Obj} (a b : G.R)

namespace Obj

abbrev crop (X : C.Obj) (a b : G.R) := ((X.rollIm a).obj.rollIm b).quo

@[legal] theorem legal_crop : Legal (@crop G kx C _) := by unfold crop; legal

abbrev cropProj (X : C.Obj) (a b : G.R) := ((X.rollIm a).obj.rollIm b).proj

theorem Free.crop {a b B m} (h : X.Free B m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b ≤ B) : (X.crop a b).Free b m := by
  exact (Sub.free_obj.mpr (Sub.Free.roll h a)).quo_prefix hb
    (le_max_of_le_left (by rw [max_eq_left ha]; linarith))

end Obj

namespace Hom

theorem carries_rollIm (f : X ⟶ₕ Y) (t) : f.image (X.rollIm t) ≤ Y.rollIm t := by
  rw [image_rollIm]
  apply Obj.Sub.roll_le_rollIm

abbrev onCrop (f : X ⟶ₕ Y) := f.subMap _ _ (f.carries_rollIm a)

/-- Crop a morphism. -/
def crop (f : X ⟶ₕ Y) : X.crop a b ⟶ₕ Y.crop a b :=
  (f.onCrop a).quoMap _ _ ((f.onCrop a).carries_rollIm b)

@[legal] theorem legal_crop : Legal (@crop G kx C _) := by unfold crop onCrop; legal

theorem crop_proj {s} (f : X ⟶ₕ Y) (x : (X.rollIm a).obj.El s) :
    f.crop a b (X.cropProj a b x) = Y.cropProj a b (f.onCrop a x) := by
  exact quoMap_proj ..

theorem crop_ext {f g : X.crop a b ⟶ₕ Z}
    (h : ∀ x : (X.rollIm a).obj.El ⊤, f (X.cropProj a b x) = g (X.cropProj a b x)) :
    f = g := by
  ext y
  obtain ⟨x,rfl⟩ := ((X.rollIm a).obj.rollIm b).proj_surjective y
  exact h x

theorem Injective.quo_prefix {B m n} {f : X ⟶ₕ Y} (hf : f.Injective)
    (hx : X.Free B m) (hy : Y.Free B n) :
    (f.quoMap _ _ (f.carries_rollIm b)).Injective := by
  intro s x y e
  obtain ⟨x,rfl⟩ := (X.rollIm b).proj_surjective x
  obtain ⟨y,rfl⟩ := (X.rollIm b).proj_surjective y
  rw [quoMap_proj, quoMap_proj, Obj.Sub.proj_eq, hy.im, Obj.mem_rollKer,
    ← apply_sub, ← apply_roll] at e
  rw [Obj.Sub.proj_eq, hx.im, Obj.mem_rollKer]
  exact hf (e.trans (apply_zero _).symm)

theorem Injective.crop {B m n} {f : X ⟶ₕ Y} (hf : f.Injective)
    (hx : X.Free B m) (hy : Y.Free B n) :
    (f.crop a b).Injective := by
  refine Injective.quo_prefix _ ?_ (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hx _))
    (Obj.Sub.free_obj.mpr (Obj.Sub.Free.roll hy _))

  intro s x y e
  apply (X.rollIm a).inc_injective
  apply hf
  simpa only [onCrop, inc_subMap] using congrArg (fun x => (Y.rollIm a).inc x) e

end Hom
end OAI.NumberTheory.RankCircuits.HX
