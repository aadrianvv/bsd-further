/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical


namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  {X Y Z W : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α]
  (L : Label X.End α)


variable [Nonempty β] [StandardBorelSpace α] [StandardBorelSpace β]
  (M : Label Y.End β)

@[simp] lemma fst_tensor : (L.tensor M).fst = L.tensorRight Y :=
  fst_pair (L.commutes_cylinders M)

@[simp] lemma snd_tensor : (L.tensor M).snd = M.tensorLeft X :=
  snd_pair (L.commutes_cylinders M)

lemma proj_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).proj (s ×ˢ t) = L.proj s * M.proj t := by
  rw [proj_prod _ hs ht, fst_tensor, snd_tensor, proj_tensorRight, proj_tensorLeft,
    ← Arr.comp_mul_comp (by wt) (by wt)]
  simp

lemma cut_tensor {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (L.tensor M).cut (s ×ˢ t) = L.cut s * M.cut t := by
  rw [cut, proj_tensor _ _ hs ht, Arr.im_mul]
  rfl

lemma law_tensor : (L.tensor M).law = L.law.prod M.law := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [law_apply _ (hs.prod ht), L.law_apply hs, M.law_apply ht, rr_event, rr_event, rr_event,
    proj_tensor _ _ hs ht, Arr.len_mul, ENNReal.ofReal_mul (Arr.len_nonneg _)]

variable {L M}

lemma Intertwines.tensor {L' : Label Z.End α} {M' : Label W.End β}
    {f g} (h : L.Intertwines L' f) (k : M.Intertwines M' g) :
    (L.tensor M).Intertwines (L'.tensor M') (f*g) := by
  apply intertwines_prod
  · rw [fst_tensor, fst_tensor]; exact h.tensorRight k.on
  · rw [snd_tensor, snd_tensor]; exact k.tensorLeft h.on

variable {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] [Nonempty γ] [Nonempty δ]

lemma map_tensor (L : Label X.End α) (M : Label Y.End β)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.tensor M).map (Prod.map f g) = (L.map f).tensor (M.map g) := by
  rw [tensor, map_prodMap_pair (L.commutes_cylinders M) hf hg,
    map_tensorRight _ _ hf, map_tensorLeft _ _ hg]
  rfl

variable (L M)

end Label
end OAI.NumberTheory.BSD.RADCOM
