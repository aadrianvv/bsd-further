/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension

/-!
# Masking and rank

Masks restrict row/column spaces; disjointness of row spaces via disjoint masks.
The Moore–Penrose inverse respects a mask decomposition.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion
variable {ι κ γ C S : Type}

namespace QMat

section

variable {A : QMat ι κ} {B : QMat γ κ}

/-- Any row containment remains true after masking the column set on both sides. -/
theorem RowLE.colsOn (h : A.RowLE B) (s : Set κ) : (A.colsOn s).RowLE (B.colsOn s) := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul]
  exact mul_rowLE ..

theorem RowLE.colsOn_eq (h : A.RowLE B) {s : Set κ} (he : B.colsOn s = B) :
    A.colsOn s = A := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul, he]

theorem RowLE.colsOn_zero (h : A.RowLE B) {s : Set κ} (he : B.colsOn s = 0) :
    A.colsOn s = 0 := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul, he, mul_zero]

theorem RowLE.rowsOn (h : A.RowLE B) (s : Set ι) : (A.rowsOn s).RowLE B := by
  obtain ⟨M,rfl⟩ := h
  rw [rowsOn_mul]
  exact mul_rowLE ..

@[simp] theorem rowsOn_rowLE (A : QMat ι κ) (s : Set ι) : (A.rowsOn s).RowLE A :=
  (RowLE.refl A).rowsOn s

theorem disjoint_rowSpace_of_colsOn {s : Set κ}
    (hA : A.colsOn s = A) (hB : B.colsOn s = 0) :
    Disjoint A.rowSpace B.rowSpace := by
  refine Submodule.disjoint_def.mpr ?_
  intro v hva hvb
  exact ((rowLE_iff_mem.mpr hva).colsOn_eq hA).symm.trans
    ((rowLE_iff_mem.mpr hvb).colsOn_zero hB)

theorem disjoint_rowSpace_colsOn {s t : Set κ} (A : QMat ι κ) (B : QMat γ κ)
    (hd : Disjoint s t) :
    Disjoint (A.colsOn s).rowSpace (B.colsOn t).rowSpace :=
  disjoint_rowSpace_of_colsOn (colsOn_idem ..)
    (by rw [colsOn_colsOn, Set.disjoint_iff_inter_eq_empty.mp hd.symm, colsOn_empty])

end

section

variable {A : QMat ι κ} {B : QMat ι γ}

theorem ColLE.colsOn (h : A.ColLE B) (s : Set κ) : (A.colsOn s).ColLE B := by
  obtain ⟨M,rfl⟩ := h
  rw [colsOn_mul]
  exact mul_colLE ..

@[simp] theorem colsOn_colLE (A : QMat ι κ) (s : Set κ) : (A.colsOn s).ColLE A :=
  (ColLE.refl A).colsOn s

end

end QMat

namespace HMat

theorem colsOn_eq_of_rowLE {A : HMat ι} {s : Set ι} (hA : A.onSet s = A)
    {B : QMat κ ι} (h : B.RowLE A.mat) :
    B.colsOn s = B :=
  h.colsOn_eq ((onSet_eq_self_iff_colsOn ..).mp hA)

theorem onSet_eq_of_rowLE {A : HMat ι} {s : Set ι} (hA : A.onSet s = A)
    {B : HMat ι} (h : B.mat.RowLE A.mat) :
    B.onSet s = B :=
  (onSet_eq_self_iff_colsOn ..).mpr (colsOn_eq_of_rowLE hA h)

theorem disjoint_rowSpace_onSet (A B : HMat ι) {s t : Set ι} (hd : Disjoint s t) :
    Disjoint (A.onSet s).mat.rowSpace (B.onSet t).mat.rowSpace :=
  QMat.disjoint_rowSpace_colsOn _ _ hd

variable [SetLike S ℍ] {A : HMat ι} {K : C → S} {c : ι → C}

theorem Graded.onSet_rowLE (hA : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat.RowLE A.mat := by
  rw [hA.onSet_eq_rowsOn]
  exact QMat.rowsOn_rowLE ..

theorem Graded.colsOn_rowLE (hA : A.Graded K c) {B : QMat κ ι}
    (h : B.RowLE A.mat) (s : Set C) :
    (B.colsOn (c ⁻¹' s)).RowLE (A.onSet (c ⁻¹' s)).mat := by
  rw [hA.onSet_eq_colsOn]; exact h.colsOn _

theorem Graded.rowLE_onSet (hA : A.Graded K c) {B : HMat ι}
    (h : B.mat.RowLE A.mat) (s : Set C) :
    (B.onSet (c ⁻¹' s)).mat.RowLE (A.onSet (c ⁻¹' s)).mat := by
  rw [mat_onSet, QMat.colsOn_rowsOn]
  exact (hA.colsOn_rowLE h s).rowsOn _

end HMat

end OAI.NumberTheory.BSD.RADCOM
