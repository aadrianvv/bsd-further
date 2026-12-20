/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HasMom

/-!
# All moments: API and composition with pleasant functions
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {X Y Z : Type*} [MeasurableSpace X] {μ : Measure X}
  [PseudoMetricSpace Y] [Zero Y] [PseudoMetricSpace Z] [Zero Z]
  {f : X → Y}

namespace HasMom

@[fun_prop] theorem const [IsFiniteMeasure μ] (y : Y) : HasMom μ (fun _ ↦ y) where
  stronglyMeasurable := stronglyMeasurable_const
  moments _ := integrable_const _

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable {g : X → E} (hg : HasMom μ g) : Integrable g μ :=
  (hg.moments 1).mono' hg.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp)

theorem integrable_comp {g : Y → E} (hf : HasMom μ f) (hg : Pleasant g) :
    Integrable (fun x ↦ g (f x)) μ := by
  obtain ⟨C,n,_,h⟩ := hg.growth
  exact ((hf.moments n).const_mul C).mono'
    (hg.comp_stronglyMeasurable hf.stronglyMeasurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [dist_zero_right] using h (f x))

@[fun_prop] theorem comp {g : Y → Z} (hf : HasMom μ f) (hg : Pleasant g) :
    HasMom μ (fun x ↦ g (f x)) where
  stronglyMeasurable := hg.comp_stronglyMeasurable hf.stronglyMeasurable
  moments n := hf.integrable_comp (g := fun y ↦ (1 + dist (g y) 0)^n) (by fun_prop)

@[fun_prop] theorem prodMk {g : X → Z} (hf : HasMom μ f) (hg : HasMom μ g) :
    HasMom μ (fun x ↦ (f x, g x)) where
  stronglyMeasurable := hf.stronglyMeasurable.prodMk hg.stronglyMeasurable
  moments n := by
    apply ((hf.moments n).add (hg.moments n)).mono'
    · have := hf.stronglyMeasurable.prodMk hg.stronglyMeasurable
      exact (stronglyMeasurable_const.add (this.dist stronglyMeasurable_const)).pow n
        |>.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Prod.dist_eq,
        Prod.fst_zero, Prod.snd_zero]
      rcases max_choice (dist (f x) 0) (dist (g x) 0) with h|h
      · rw [h]; exact le_add_of_nonneg_right (by positivity)
      · rw [h]; exact le_add_of_nonneg_left (by positivity)

section
variable {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ i, PseudoMetricSpace (F i)] [∀ i, Zero (F i)]

end

theorem add {u v : X → E} (hu : HasMom μ u) (hv : HasMom μ v) :
    HasMom μ (fun x ↦ u x + v x) := by fun_prop

theorem mul {u v : X → ℝ} (hu : HasMom μ u) (hv : HasMom μ v) :
    HasMom μ (fun x ↦ u x * v x) := by fun_prop

@[fun_prop] theorem sum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {g : ι → X → E}
    (hg : ∀ i ∈ s, HasMom μ (g i)) : HasMom μ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (by simp)).add (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

@[fun_prop] theorem prod [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {g : ι → X → ℝ}
    (hg : ∀ i ∈ s, HasMom μ (g i)) : HasMom μ (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (by simp)).mul (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

theorem avg_mono_ae {f g : X → ℝ} (hf : HasMom μ f) (hg : HasMom μ g)
    (h : f ≤ᵐ[μ] g) : avg μ f ≤ avg μ g := by
  rw [avg_eq hf.integrable, avg_eq hg.integrable]
  exact integral_mono_ae hf.integrable hg.integrable h

theorem avg_mono {f g : X → ℝ} (hf : HasMom μ f) (hg : HasMom μ g)
    (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  hf.avg_mono_ae hg (Eventually.of_forall h)

@[fun_prop] theorem id [PseudoMetricSpace X] [Zero X] [Nice μ] :
    HasMom μ (fun x ↦ x) where
  stronglyMeasurable := by
    have := Nice.borel μ
    have := Nice.sc μ
    exact Pleasant.id.stronglyMeasurable
  moments := Nice.moments

end HasMom

@[fun_prop] theorem Pleasant.hasMom [PseudoMetricSpace X] [Zero X] [Nice μ]
    (hf : Pleasant f) : HasMom μ f := HasMom.id.comp hf

@[fun_prop] theorem Pleasant.prod {ι : Type*} (s : Finset ι) {g : ι → Y → ℝ}
    (hg : ∀ i ∈ s, Pleasant (g i)) : Pleasant (fun y ↦ ∏ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Pleasant.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (by simp)).mul (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
