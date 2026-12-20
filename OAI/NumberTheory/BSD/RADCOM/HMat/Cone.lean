/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Positive cone: trace, duality and compact intervals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

namespace HMat

open scoped RealInnerProductSpace
variable {ι κ : Type} {A B C : HMat ι} {s : Finset ι}

section Trace

theorem tr_pull (A : HMat ι) (X : QMat ι κ) :
    (A.pull X).tr = ⟪A, X.cov⟫ := by
  rw [tr, mat_pull, QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc, inner_eq_tr, mat_cov]

theorem tr_push (A : HMat ι) (X : QMat κ ι) :
    (A.push X).tr = ⟪A, X.sq⟫ := by
  rw [← pull_adj, tr_pull, QMat.cov_adj]

theorem norm_le_tr (h : 0 ≤ A) : ‖A‖ ≤ A.tr := by
  obtain ⟨X, rfl⟩ := exists_sq h
  rw [tr_sq, ← norm_mat, mat_sq, pow_two]
  simpa using QMat.norm_mul_le X.adj X

theorem tr_eq_zero (h : 0 ≤ A) : A.tr = 0 ↔ A = 0 := by
  refine ⟨fun e => norm_le_zero_iff.mp ((norm_le_tr h).trans e.le), ?_⟩
  rintro rfl
  exact tr_zero

theorem inner_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ ⟪A, B⟫ := by
  obtain ⟨X, rfl⟩ := exists_sq hb
  rw [← tr_push]
  exact tr_nonneg (push_nonneg ha _)

theorem inner_mono_right (ha : 0 ≤ A) (h : B ≤ C) : ⟪A, B⟫ ≤ ⟪A, C⟫ := by
  rw [← sub_nonneg, ← inner_sub_right]
  exact inner_nonneg ha (sub_nonneg.mpr h)

theorem inner_mono_left (ha : 0 ≤ A) (h : B ≤ C) : ⟪B, A⟫ ≤ ⟪C, A⟫ := by
  rw [← sub_nonneg, ← inner_sub_left]
  exact inner_nonneg (sub_nonneg.mpr h) ha

theorem norm_mono (ha : 0 ≤ A) (h : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← real_inner_self_eq_norm_sq]
  exact (inner_mono_right ha h).trans (inner_mono_left (ha.trans h) h)

end Trace

section Compact

theorem On.of_between (ha : A.On s) (hc : C.On s) (hl : A ≤ B) (hu : B ≤ C) :
    B.On s := by
  have h := (hc.sub ha).of_le (sub_nonneg.mpr hl) (sub_le_sub_right hu A)
  simpa using h.add ha

theorem isCompact_on_norm_le (s : Finset ι) (c : ℝ) :
    IsCompact {A : HMat ι | A.On s ∧ ‖A‖ ≤ c} := by
  have h := (isCompact_closedBall (0 : HMat s) c).image (pullL (QMat.pick s)).continuous
  refine h.of_isClosed_subset ((isClosed_on s).inter (isClosed_le continuous_norm
    continuous_const)) ?_
  rintro A ⟨ha, hc⟩
  exact ⟨A.restr s, by simpa [ha.norm_restr], ha.restr_pull_pick⟩

instance : CompactIccSpace (HMat ι) where
  isCompact_Icc {A B} := by
    obtain ⟨s, ha, hb⟩ := (A.eventually_on.and B.eventually_on).exists
    refine (isCompact_on_norm_le s (‖B-A‖ + ‖A‖)).of_isClosed_subset isClosed_Icc ?_
    rintro C ⟨hl, hu⟩
    refine ⟨ha.of_between hb hl hu, (norm_le_norm_sub_add C A).trans ?_⟩
    exact add_le_add_left (norm_mono (sub_nonneg.mpr hl) (sub_le_sub_right hu A)) _

end Compact

end HMat
end OAI.NumberTheory.BSD.RADCOM
