/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι) [FlagTheory.{u}]

variable [LinearOrder ι]

omit [FlagTheory.{u}] in
lemma grade_grade : Grade 1 b.grade where
  nonneg := zero_le_one
  top := b.split_top.grade
  mono := b.mono_grade
  len_eq _ := by rw [len_grade, one_mul]

lemma cut_grF (x : F L) (t : ℝ) : cut (b.grF x) t = b.grade (cut x t) :=
  b.grade_grade.toPush.cut_push x t

lemma fits_grF (x : F L) : b.Fits (b.grF x) := by
  intro t
  rw [cut_grF]
  apply split_grade

lemma Fits.grF {b : Blocks L ι} {x} (hx : b.Fits x) : b.grF x = x :=
  cut_ext fun t => (b.cut_grF ..).trans (hx t).grade

lemma dist_sq_grF (x y : F L) : dist (b.grF x) (b.grF y) ^ 2 ≤ dist x y ^ 2 :=
  (b.grade_grade.toPush.dist_push_sq_le x y).trans_eq (one_mul _)

variable (s : ι → ℝ) (T : F L → F L)

/-- One descent step with offset `s`. -/
def step (x : F L) :=
  b.add (b.grF (halfChord (b.add x s) (T (b.add x s)))) (-s)

end OAI.NumberTheory.ShaFiniteness.Blocks
