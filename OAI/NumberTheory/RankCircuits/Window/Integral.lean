/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

lemma int_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (h : MeasurePreserving φ μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at *
  exact (integral_map h.measurable.aemeasurable hg).symm

variable {f g : α → ℝ} {c : ℝ}

lemma intable_of_bound (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ g x) : Integrable f μ := by
  exact hg.mono' hf (Eventually.of_forall h)

lemma intable_c [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  intable_of_bound _ (integrable_const c) hf h

lemma abs_int_bound (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ x, |f x| ≤ g x) (h' : ∫ x, g x ∂μ ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg (Eventually.of_forall h)).trans h'

variable [IsProbabilityMeasure μ]

lemma abs_int_le (h : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c :=
  abs_int_bound (fun _ => c) (integrable_const c) h (by simp)

end OAI.NumberTheory.RankCircuits.Window
