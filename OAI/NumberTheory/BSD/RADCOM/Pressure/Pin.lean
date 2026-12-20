/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology NNReal

variable {L : Type*} [ValLat L] {D : Deg L ℝ} {x y : L} {t s c : ℝ}

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma le_pinCost_iff :
    c ≤ D.pinCost x t s ↔ ∀ y, D.Reg y →
      c ≤ -D.deg y + t * gap x y + s * gap y x := by
  simp only [pinCost, ← D.pinCost_pObj, le_sub_comm (a := c), h.P_le_iff]

lemma pinCost_le (x : L) (t s : ℝ) (hy : D.Reg y) :
    D.pinCost x t s ≤ -D.deg y + t * gap x y + s * gap y x :=
  h.le_pinCost_iff.mp le_rfl y hy

lemma pinCost_le_neg (hx : D.Reg x) (t s : ℝ) : D.pinCost x t s ≤ -D.deg x := by
  simpa using h.pinCost_le x t s hx

lemma pinCost_le_d1 (x : L) (t : ℝ) (hy : D.Reg y) :
    D.pinCost x t t ≤ -D.deg y + t * d1 x y := by
  rw [d1, mul_add, ← add_assoc]
  exact h.pinCost_le x t t hy

lemma le_pinCost_diag_iff :
    c ≤ D.pinCost x t t ↔ ∀ y, D.Reg y → c ≤ -D.deg y + t * d1 x y := by
  simp only [h.le_pinCost_iff, d1, mul_add, ← add_assoc]

lemma pinCost_mono (x : L) {u v : ℝ} (ht : t ≤ u) (hs : s ≤ v) :
    D.pinCost x t s ≤ D.pinCost x u v :=
  h.le_pinCost_iff.mpr fun _ hy ↦ (h.pinCost_le x t s hy).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (gap_nonneg ..)))
    (mul_le_mul_of_nonneg_right hs (gap_nonneg ..)))

lemma monotone_pinCost (x : L) : Monotone (fun t ↦ D.pinCost x t t) :=
  fun _ _ hts ↦ h.pinCost_mono x hts hts

lemma sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    D.pinCost x t s - D.pinCost y t s ≤ t * gap x y + s * gap y x := by
  have k : D.P (.single (t+s) y) t - D.P (.single (t+s) x) t ≤ (t+s) * gap y x := by
    simpa using h.P_change (q := Pens.single (t+s) y)
      ((Pens.single_nonneg (t+s) x).mpr ht) rfl t
  rw [pinCost, pinCost]
  linear_combination k - t * gap_sub_rev x y

lemma abs_sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    |D.pinCost x t s - D.pinCost y t s| ≤ max t s * d1 x y := by
  have aux (x y : L) : D.pinCost x t s - D.pinCost y t s ≤ max t s * d1 x y := by
    rw [d1, mul_add]
    exact (h.sub_pinCost_le ht x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (gap_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (gap_nonneg ..)))
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [d1_comm]; exact aux y x⟩

lemma abs_sub_pinCost_diag_le (ht : 0 ≤ t) (x y : L) :
    |D.pinCost x t t - D.pinCost y t t| ≤ t * d1 x y := by
  simpa using h.abs_sub_pinCost_le (add_nonneg ht ht) x y

variable [TopologicalSpace L] [ContinuousLen L] [ContinuousInf L] {α : Type*}

lemma continuous_pinCost' [TopologicalSpace α] {f : α → L} {g k : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun i ↦ D.pinCost (f i) (g i) (k i)) :=
  (hg.mul hf.len).sub (h.continuous_P' (Pens.continuous_single (hg.add hk) hf) hg)

end Feasible

lemma Feasible.exists_le_pinCost (h : D.Feasible) {δ : ℝ} (hδ : 0 < δ)
    (near : ∀ y, D.Reg y → d1 y x < δ → c ≤ -D.deg y) :
    ∃ t : ℝ, c ≤ D.pinCost x t t := by
  obtain ⟨b, hb⟩ := h.bdd
  let t := max 0 ((c + b) / δ)
  have ht : 0 ≤ t := le_max_left ..
  have ht' : c + b ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  refine ⟨t, h.le_pinCost_diag_iff.mpr fun y hy ↦ ?_⟩
  rw [d1_comm]
  rcases lt_or_ge (d1 y x) δ with hl | hl
  · exact (near y hy hl).trans (le_add_of_nonneg_right (mul_nonneg ht (d1_nonneg ..)))
  · linarith only [hb hy, ht', mul_le_mul_of_nonneg_left hl ht]

end OAI.NumberTheory.BSD.RADCOM.Deg
