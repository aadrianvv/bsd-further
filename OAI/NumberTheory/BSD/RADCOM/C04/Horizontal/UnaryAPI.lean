/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Unary
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# The unary register
-/

set_option maxHeartbeats 70000

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace Mold
open Budget

@[simp] theorem id_unary (w : ℝ) (D : ℕ) : (Mold.unary w).id D = 1 := rfl

@[simp] theorem good_unary (g : Ground) (w : ℝ) : (Mold.unary w).Good g := by
  have hs : ∀ᶠ D in divFilter, entries (Mold.unary w).id D ⊆ ({0} ∪ {1} : Set KB) := by
    filter_upwards with D
    rw [entries_subset, id_unary]
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  exact ⟨fits_usize _, (based_zero.union based_one).subset hs,
    (pays_zero.union pays_one).subset hs, by simp⟩

theorem global_unary (g : Ground) (w : ℝ) : (Mold.unary w).id.Global g :=
  let h := good_unary g w
  ⟨⟨h, h, rfl, h.2.1, h.2.2.2, h.2.2.2⟩, 0, h.2.2.1⟩

theorem rate_unary (w : ℝ) :
    Tendsto (Mold.unary w).id.rate divFilter (𝓝 (max w 0)) := by
  refine (tendsto_usize w).congr (fun D => ?_)
  rw [Mat.rate, id_unary, Matrix.rank_one, grade_unary, pow_one]
  rw [show Fintype.card ((unary w).ix D) = usize w D from Fintype.card_fin _]
  rfl

end Mold

namespace Coh

private theorem neutral_iso {W : Coh} {A B : W.C.Ob} (h : W.Neutral A)
    {f : W.C.Arr} (hf : f :ₒ A ⟶ B) (hi : f.Iso) : W.Neutral B := by
  rw [neutral_iff]
  refine ⟨h.bundle.of_iso hf hi, (W.d_iso hf hi).symm.trans h.eq, ?_⟩
  intro X hx
  have hg : f.inv :ₒ B ⟶ A := by wt
  rw [← hx.deg_map_of_iso hg hi.inv]
  exact h.le (hx.map h.bundle hg)

variable (W : Coh) [W.Coords] (t t' w : ℝ)

theorem neutral_unary : W.Neutral (W.unary t w) :=
  neutral_iso (W.lit.neutral (Mold.good_unary ⊤ w)) (Ob.enter_on _ t) (Ob.iso_enter ..)

@[wt] theorem bundle_unary : W.Bundle (W.unary t w) :=
  (W.neutral_unary t w).bundle

@[simp] theorem r_literal_unary : W.r (W.lit.obj (.unary w)) = max w 0 := by
  have r := tendsto_nhds_unique (W.lit.rank (Mold.global_unary ⊤ w))
    ((Mold.rate_unary w).mono_left W.lit.ultra_le)
  rw [W.lit.map_id (Mold.good_unary ..)] at r
  simpa using r

@[simp] theorem r_unary : W.r (W.unary t w) = max w 0 :=
  (W.r_iso (Ob.enter_on (W.lit.obj _) t) (Ob.iso_enter ..)).symm.trans
    (W.r_literal_unary _)

@[simp] theorem d_unary : W.d (W.unary t w) = 0 := (W.neutral_unary ..).eq

variable {V : Coh} [V.Coords]

theorem Map.unary {W : Coh} [W.Coords] (F : W.Map V) [F.Coords] (t w : ℝ) :
    F.c.ob (W.unary t w) = V.unary t w := by
  rw [Coh.unary, Coh.unary, F.c.ob_tagT, F.lit_obj (Mold.good_unary ..)]

/-! ## Retagging -/

@[expose] def unaryIn : W.C.Arr := (W.lit.obj (.unary w)).enter t

@[expose] def unaryTag : W.C.Arr :=
  W.unaryIn t' w ⊚ (W.unaryIn t w).inv

@[wt, simp] theorem src_unaryIn : (W.unaryIn t w).src = W.lit.obj (.unary w) :=
  Ob.src_enter ..

@[wt, simp] theorem tgt_unaryIn : (W.unaryIn t w).tgt = W.unary t w :=
  Ob.tgt_enter ..

theorem unaryIn_on : W.unaryIn t w :ₒ W.lit.obj (.unary w) ⟶ W.unary t w := by wt

@[wt] theorem iso_unaryIn : (W.unaryIn t w).Iso :=
  Ob.iso_enter ..

theorem Map.unaryIn {W : Coh} [W.Coords] (F : W.Map V) [F.Coords] (t w : ℝ) :
    F.c.arr (W.unaryIn t w) = V.unaryIn t w := by
  rw [Coh.unaryIn, Coh.unaryIn, F.c.arr_enterT, F.lit_obj (Mold.good_unary ..)]

@[wt, simp] theorem src_unaryTag : (W.unaryTag t t' w).src = W.unary t w := by
  unfold unaryTag; wt

@[wt, simp] theorem tgt_unaryTag : (W.unaryTag t t' w).tgt = W.unary t' w := by
  unfold unaryTag; wt

theorem unaryTag_on : W.unaryTag t t' w :ₒ W.unary t w ⟶ W.unary t' w := by wt

@[wt] theorem iso_unaryTag : (W.unaryTag t t' w).Iso := by
  unfold unaryTag; wt

@[simp] theorem unaryTag_unaryIn : W.unaryTag t t' w ⊚ W.unaryIn t w = W.unaryIn t' w := by
  rwₒ [unaryTag, Arr.comp_assoc, (W.iso_unaryIn ..).inv_comp, Arr.comp_id]

end Coh
end OAI.NumberTheory.BSD.RADCOM
