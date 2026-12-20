/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

/-!
# Mixing and grading flags

These definitions handle arbitrary finite direct decompositions; in particular
ones coming from coordinate projectors in the spectator ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

universe u
variable {L : Type u} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

section
variable [FTh L]

/-- Cutwise splitting. -/
def Fits (x : F L) : Prop := ∀ t, b.Split (cut x t)

/-- Assemble a blockwise choice. The fit condition on inputs is not required. -/
def mix (x : ι → F L) : F L :=
  assemble (F L) (fun t => b.glue fun i => cut (x i) t)

/-- Scalar scores per block. -/
def flag (s : ι → ℝ) : F L := b.mix fun i => anchor (s i)

/-- Translation by a block score. -/
def add (x : F L) (s : ι → ℝ) : F L := b.mix fun i => shift x (s i)

/-- Grade in block order. -/
def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
end

lemma gap_glue (A C : ι → L) :
    gap (b.glue A) (b.glue C) ≤ ∑ i, gap (A i) (C i) := by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue, block_inf_glue]
  exact gap_inf_left_le _ _ _

lemma dist_glue (A C : ι → L) :
    dist (b.glue A) (b.glue C) ≤ ∑ i, dist (A i) (C i) := by
  simp_rw [dist_eq_d1, d1_eq, Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)

lemma continuous_glue : Continuous b.glue := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => b.dist_glue y x) ?_
  have hc : Continuous fun y : ι → L => ∑ i, dist (y i) (x i) := by fun_prop
  simpa using hc.tendsto x

private lemma abs_tail (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) (if t ≤ 0 then ⊤ else ⊥) := by
  unfold tailLen; split
  · rw [dist_top, abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero, dist_bot, abs_of_nonneg (len_nonneg _)]

variable [FTh L]

lemma cut_mix (x : ι → F L) (t : ℝ) :
    cut (b.mix x) t = b.glue fun i => cut (x i) t := by
  refine congrFun (cut_assemble ⟨fun _ _ h => b.mono_glue fun i => antitone_cut _ h,
    fun t => b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i => cut_left (x i) t), ?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _ => (isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (by fun_prop) |>.mul ?_
    have anti : Antitone fun t => len (b.glue fun i => cut (x i) t) :=
      fun _ _ h => len_mono (b.mono_glue fun i => antitone_cut _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h : b.glue (fun _ => if v ≤ 0 then ⊤ else ⊥) = if v ≤ 0 then ⊤ else ⊥ := by
      by_cases v ≤ 0
      · simpa [*] using show b.glue _ = _ from b.split_top
      · simpa [*] using show b.glue _ = _ from b.split_bot
    simp_rw [Real.norm_eq_abs, abs_mul, abs_tail, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs => rw [← h]
    apply dist_glue

lemma fits_mix (x : ι → F L) : b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s : ι → ℝ) : b.Fits (b.flag s) := b.fits_mix _

lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor, mask_eq_glue]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor]; split <;> simp

lemma Fits.mix_const {b : Blocks L ι} {x} (hx : b.Fits x) : b.mix (fun _ => x) = x :=
  cut_ext fun t => (cut_mix ..).trans (hx t)

end OAI.NumberTheory.ShaFiniteness.Blocks
