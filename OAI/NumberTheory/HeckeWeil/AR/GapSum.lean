/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Gaps of sums. Rank additivity defects.

* Gap from `x` to `y` subadditive on joins (in `x`) or meets (in `y`).
* `redundancy` = defect in rank additivity on a finite family. Monotone in the
  indexing finset; monotone in the family members.
* `Nominal s x w e` for almost direct family `x` of approximate ranks `w`,
  both claims within summed error budget `e`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {L α : Type*}

namespace Val
variable [Lattice L] (v : Val L)

lemma gap_add_source (x y z : L) : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  simpa only [sup_idem] using v.gap_sup_le x y z z

lemma gap_add_target (x y z : L) : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  simpa only [inf_idem] using v.gap_inf_le x x y z

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    v.gap (s.sup x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

end Val

section
variable [ValLat L]

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z :=
  (lenVal L).gap_add_source ..

lemma gap_add_target (x y z : L) : gap x (y ⊓ z) ≤ gap x y + gap x z :=
  (lenVal L).gap_add_target ..

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_sup_sum ..

end

variable [RankLat L]

lemma gap_le_len (x y : L) : gap x y ≤ len x :=
  sub_le_self _ (len_nonneg _)

lemma len_add_sup (x y : L) : len (x ⊔ y) ≤ len x + len y := by
  rw [← len_val]
  exact le_add_of_nonneg_left (len_nonneg _)

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  simpa [gap_eq] using gap_sup_sum s x ⊥

/-- Directness defect. -/
def redundancy (s : Finset α) (x : α → L) :=
  (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

variable {s t : Finset α} {x y : α → L}

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_mono (h : ∀ i ∈ s, x i ≤ y i) : redundancy s x ≤ redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi, redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

/-- Nominal masses of almost-direct cells. -/
def Nominal (s : Finset α) (x : α → L) (w : α → ℝ) (e : ℝ) : Prop :=
  (∑ i ∈ s, |len (x i) - w i|) + redundancy s x ≤ e

namespace Nominal

variable {w : α → ℝ} {e : ℝ} (h : Nominal s x w e)
include h

end Nominal

end OAI.NumberTheory.HeckeWeil.AR
