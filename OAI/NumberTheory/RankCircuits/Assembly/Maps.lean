/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace HX.Hom

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}
variable {f : X ⟶ₕ Y}

namespace Surjective

def cutMap (e : f.Surjective) : CutMap X Y :=
  ⟨f.image,fun _ _ => f.image_mono,by simp,e.range,by legal⟩

def push (e : f.Surjective) : X.Flag → Y.Flag := e.cutMap.map

@[legal] theorem legal_cutMap : Legal (@cutMap G _ C) := by unfold cutMap; legal
@[legal] theorem legal_push : Legal (@push G _ C) := by unfold push; legal

variable (e : f.Surjective) (F G' : X.Flag) (H : Y.Flag)

@[simp] theorem cut_push (t) : (e.push F).cut t = f.image (F.cut t) := rfl
theorem push_le : e.push F ≤ H ↔ F.Via f H := Iff.rfl
theorem via_push : F.Via f (e.push F) := (e.push_le ..).mp le_rfl

@[simp] theorem push_zero : e.push 0 = 0 := e.cutMap.map_zero
@[simp] theorem push_shift (a m) : e.push (F.shift a m) = (e.push F).shift a m :=
  e.cutMap.map_shift ..

@[simp] theorem push_scale (a m) : e.push (F.scale a m) = (e.push F).scale a m :=
  e.cutMap.map_scale ..
@[simp] theorem push_sup : e.push (F ⊔ G') = e.push F ⊔ e.push G' := by ext1; simp [image_sup]

theorem push_add_le : e.push (F+G') ≤ e.push F + e.push G' :=
  (e.push_le ..).mpr ((e.via_push F).plus (e.via_push G'))

theorem over_push_eq : (e.push F).over H = F.leak f H := by layer t; rfl
theorem over_push_le : (e.push F).over (e.push G') ≤ F.over G' := by
  layer t
  rw [cut_push,cut_push]
  exact f.leak_image_le ..

end Surjective

namespace Injective

def cutMap (i : f.Injective) : CutMap Y X :=
  ⟨f.preimage,fun _ _ => f.preimage_mono,i.ker,by simp,by legal⟩

def pull (i : f.Injective) : Y.Flag → X.Flag := i.cutMap.map

@[legal] theorem legal_cutMap : Legal (@cutMap G _ C) := by unfold cutMap; legal

variable (i : f.Injective) (F G' : Y.Flag) (H : X.Flag)


@[simp] theorem cut_pull (t) : (i.pull F).cut t = f.preimage (F.cut t) := rfl

end Injective
