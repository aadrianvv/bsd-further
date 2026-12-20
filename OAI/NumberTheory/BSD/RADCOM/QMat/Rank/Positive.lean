/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Rank and positivity of quaternion forms

* Pullback along a full-row frame X identifies forms (and their PSD cone)
  with those supported in its row space. Inverse via pullback along X.pinv.
* Domination up to a positive multiple is equivalent, on PSD, to row containment.
* PSD sums have row space the supremum of the row spaces.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open QMat

variable {ι κ η : Type}
variable {A B : HMat ι}

namespace HMat

theorem rowLE_iff_colLE : A.mat.RowLE B.mat ↔ A.mat.ColLE B.mat := by
  rw [← colLE_adj_adj, adj_mat, adj_mat]

theorem rowProj_eq_colProj (A : HMat ι) : A.mat.rowProj = A.mat.colProj := by
  rw [← rowProj_adj, adj_mat]

theorem disjoint_rowSpace_iff_colSpace :
    Disjoint A.mat.rowSpace B.mat.rowSpace ↔ Disjoint A.mat.colSpace B.mat.colSpace := by
  rw [← disjoint_colSpace_adj_adj, adj_mat, adj_mat]

theorem rank_add_eq :
    (A+B).mat.rank = A.mat.rank + B.mat.rank ↔ Disjoint A.mat.rowSpace B.mat.rowSpace := by
  rw [mat_add, QMat.rank_add_eq, ← disjoint_rowSpace_iff_colSpace, and_self]

section Pull

variable {X : QMat κ ι}

theorem pull_rowLE (A : HMat ι) (Y : QMat ι κ) : (A.pull Y).mat.RowLE Y := by simp

theorem rank_pull_le (A : HMat ι) (Y : QMat ι κ) : (A.pull Y).mat.rank ≤ A.mat.rank := by
  rw [mat_pull]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

theorem pull_eq_of_mul_eq {Y Z : QMat ι κ} (h : A.mat * Y = A.mat * Z) :
    A.pull Y = A.pull Z := by
  have h' := congrArg QMat.adj h
  simp only [adj_mul, adj_mat] at h'
  rw [← mat_inj, mat_pull, mat_pull, h', QMat.mul_assoc, h, QMat.mul_assoc]

theorem pull_eq_self_of_mul_eq {Y : QMat ι ι} (h : A.mat * Y = A.mat) : A.pull Y = A := by
  have h' := congrArg QMat.adj h
  rw [adj_mul, adj_mat] at h'
  rw [← mat_inj, mat_pull, h', h]

theorem pull_rowProj (h : A.mat.RowLE X) : A.pull X.rowProj = A :=
  pull_eq_self_of_mul_eq h.mul_rowProj

theorem pull_rowProj_eq_self : A.pull X.rowProj = A ↔ A.mat.RowLE X :=
  ⟨fun he => rowLE_rowProj.mp (he ▸ pull_rowLE ..), pull_rowProj⟩

theorem pull_pinv_pull (h : A.mat.RowLE X) : (A.pull X.pinv).pull X = A := by
  rw [← pull_mul, pinv_mul_self, pull_rowProj h]

theorem pull_pinv_le_pull_pinv_iff (ha : A.mat.RowLE X) (hb : B.mat.RowLE X) :
    A.pull X.pinv ≤ B.pull X.pinv ↔ A ≤ B := by
  refine ⟨fun h => ?_, fun h => pull_mono _ h⟩
  rw [← pull_pinv_pull ha, ← pull_pinv_pull hb]
  exact pull_mono _ h

end Pull
end HMat

namespace QMat

open HMat

variable {X : QMat ι κ}

end QMat

namespace HMat

section PSD

variable {X : QMat ι κ}

theorem rowSpace_pull (ha : 0 ≤ A) (X : QMat ι κ) :
    (A.pull X).mat.rowSpace = (A.mat * X).rowSpace := by
  rw [rowSpace_eq_iff]
  constructor
  · rw [mat_pull, QMat.mul_assoc]; exact mul_rowLE ..
  · rw [rowLE_iff_kernel]
    intro v hv
    rwa [← quad_eq_zero (pull_nonneg ha X), pull_quad, quad_eq_zero ha, ← QMat.mul_assoc] at hv

theorem rank_pull (ha : 0 ≤ A) (X : QMat ι κ) : (A.pull X).mat.rank = (A.mat * X).rank :=
  rank_eq_of_rowSpace_eq (rowSpace_pull ha X)

theorem pull_eq_zero_iff (ha : 0 ≤ A) :
    A.pull X = 0 ↔ A.mat * X = 0 := by
  rw [← mat_inj, mat_zero, ← rank_eq_zero, rank_pull ha, rank_eq_zero]

theorem posDef_pull_iff (ha : 0 ≤ A) :
    (A.pull X).PosDef ↔ (A.mat * X).IsFullCol := by
  rw [posDef_iff_nonneg_and_isFullCol, and_iff_right (pull_nonneg ha X),
    ← rowSpace_eq_top, rowSpace_pull ha, rowSpace_eq_top]

theorem posDef_select_iff (ha : 0 ≤ A) [Finite κ] (f : κ → ι) :
    (A.select f).PosDef ↔ (QMat.select f * A.mat).IsFullRow := by
  rw [← isFullCol_adj, adj_mul, adj_mat, ← posDef_pull_iff ha, pull_adj]
  rfl

end PSD

variable {X : QMat κ ι}

/-- Positive definite compression to any row basis. In fact it suffices that
the independent rows lie in (rather than span) the row space. -/
theorem posDef_pull_pinv (ha : 0 ≤ A) (hx : X.IsFullRow) (h : X.RowLE A.mat) :
    (A.pull X.pinv).PosDef := by
  have := hx.finite
  rw [posDef_pull_iff ha]
  exact (h.mul_right X.pinv).isFullCol (by rw [hx.mul_pinv_self]; simp)

section Order

theorem rowLE_of_le (ha : 0 ≤ A) (h : A ≤ B) : A.mat.RowLE B.mat := by
  rw [rowLE_iff_kernel]
  intro v hv
  rw [← quad_eq_zero (ha.trans h)] at hv
  rw [← quad_eq_zero ha]
  exact le_antisymm ((quad_le h v).trans_eq hv) (quad_nonneg ha v)

theorem rowLE_of_le_smul (ha : 0 ≤ A) {c : ℝ} (h : A ≤ c • B) : A.mat.RowLE B.mat :=
  (rowLE_of_le ha h).trans ((RowLE.refl _).smul c)

theorem exists_le_smul_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℝ, 0 < c ∧ A ≤ c • B := by
  obtain ⟨s,hx,hbx⟩ := B.mat.exists_row_basis
  let X := pick s * B.mat
  have hp : (B.pull X.pinv).PosDef := posDef_pull_pinv hb hx (mul_rowLE ..)
  obtain ⟨c,hc,hle⟩ := hp.exists_le_smul (A.pull X.pinv)
  refine ⟨c,hc,?_⟩
  rw [← pull_pinv_le_pull_pinv_iff (h.trans hbx) (show (c • B).mat.RowLE X from hbx.smul c),
    smul_pull]
  exact hle

theorem exists_le_rat_smul_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℚ, 0 < c ∧ A ≤ c • B := by
  obtain ⟨c,hc,hc'⟩ := exists_le_smul_of_rowLE hb h
  obtain ⟨q,hq⟩ := exists_rat_gt c
  refine ⟨q, by exact_mod_cast hc.trans hq, hc'.trans ?_⟩
  simpa only [Rat.cast_smul_eq_qsmul] using smul_le_smul_of_nonneg_right hq.le hb

theorem exists_smul_le_of_rowLE (hb : 0 ≤ B) (h : A.mat.RowLE B.mat) :
    ∃ c : ℝ, 0 < c ∧ c • A ≤ B := by
  obtain ⟨x,hx,hx'⟩ := exists_le_smul_of_rowLE hb h
  exact ⟨x⁻¹, inv_pos.mpr hx, (inv_smul_le_iff_of_pos hx).mpr hx'⟩

end Order

section Sum

theorem rowLE_add_left (ha : 0 ≤ A) (hb : 0 ≤ B) : A.mat.RowLE (A+B).mat :=
  rowLE_of_le ha (le_add_of_nonneg_right hb)

theorem rowLE_add_right (ha : 0 ≤ A) (hb : 0 ≤ B) : B.mat.RowLE (A+B).mat :=
  rowLE_of_le hb (le_add_of_nonneg_left ha)

theorem rowSpace_add (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B).mat.rowSpace = A.mat.rowSpace ⊔ B.mat.rowSpace :=
  le_antisymm (QMat.rowSpace_add_le ..)
    (sup_le (rowLE_add_left ha hb).space_le (rowLE_add_right ha hb).space_le)

theorem add_rowLE_iff (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A+B).mat.RowLE X ↔ A.mat.RowLE X ∧ B.mat.RowLE X := by
  simp only [rowLE_iff_space_le, rowSpace_add ha hb, sup_le_iff]

variable {α : Type*} {s : Finset α} {f : α → HMat ι}

theorem rowSpace_sum (h : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i).mat.rowSpace = ⨆ i ∈ s, (f i).mat.rowSpace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, rowSpace_add h.1 (Finset.sum_nonneg h.2), ih h.2, Finset.iSup_insert]

end Sum

end HMat
end OAI.NumberTheory.BSD.RADCOM
