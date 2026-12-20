/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Marks
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask

/-!
# Identities for centered marker widths
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Finset Function QMat

theorem QMat.colsOn_unitRow {α : Type} (s : Set α) (j : α) [Decidable (j ∈ s)] :
    (unitRow j).colsOn s = if j ∈ s then unitRow j else 0 := by
  classical
  split <;> apply QMat.ext <;> intro _ k <;>
    by_cases h : k = j <;> simp [colsOn_apply, unitRow, single_apply, *]

section Single

variable {ι : Type*} [Fintype ι] (y r : ι → ℕ) (a b t : ι → ℚ)

theorem centerWidth_zero_left :
    centerWidth y r 0 t = 0 := by simp [centerWidth]

@[simp] theorem diagWidth_zero :
    diagWidth y 0 = 0 := by simp [diagWidth]

theorem diagWidth_add :
    diagWidth y (a+b) = diagWidth y a + diagWidth y b := by
  simp [diagWidth, add_smul, sum_add_distrib]

theorem diagWidth_sub :
    diagWidth y (a-b) = diagWidth y a - diagWidth y b := by
  simp [diagWidth, sub_smul, sum_sub_distrib]

theorem centerWidth_onSet (s : Set ℕ) (hy : ∀ i, y i ∈ s) (hr : ∀ i, r i ∉ s) :
    (centerWidth y r a t).onSet s = diagWidth y a := by
  classical
  simp [centerWidth, HMat.onSet_sq, colsOn_unitRow, hy, hr, diagWidth]

theorem centerWidth_change (t' : ι → ℚ) (i : ι)
    (ha : ∀ j, j ≠ i → a j = b j) (ht : ∀ j, j ≠ i → t j = t' j) :
    centerWidth y r b t' = centerWidth y r a t +
      (b i • (unitRow (y i) - t' i • unitRow (r i)).sq -
       a i • (unitRow (y i) - t i • unitRow (r i)).sq) := by
  rw [← sub_eq_iff_eq_add', centerWidth, centerWidth, ←sum_sub_distrib]
  refine sum_eq_single_of_mem i (mem_univ _) ?_
  intro j _ h
  rw [ha _ h, ht _ h, sub_self]

theorem diagWidth_change (i : ι) (ha : ∀ j, j ≠ i → a j = b j) :
    diagWidth y b = diagWidth y a + (b i - a i) • (unitRow (y i)).sq := by
  simpa only [centerWidth_zero, Pi.zero_apply, zero_smul, sub_zero, sub_smul]
    using centerWidth_change y y a b 0 0 i ha (fun _ _ => rfl)

variable [DecidableEq ι]

theorem centerWidth_update (i : ι) (c : ℚ) :
    centerWidth y r (update a i c) t = centerWidth y r a t +
      (c - a i) • (unitRow (y i) - t i • unitRow (r i)).sq := by
  simpa only [update_self, sub_smul] using
    centerWidth_change y r a (update a i c) t t i
      (fun _ h => (update_of_ne h ..).symm) (fun _ _ => rfl)

theorem centerWidth_update_t (i : ι) (c : ℚ) :
    centerWidth y r a (update t i c) = centerWidth y r a t +
      a i • ((unitRow (y i) - c • unitRow (r i)).sq -
             (unitRow (y i) - t i • unitRow (r i)).sq) := by
  simpa only [update_self, smul_sub] using
    centerWidth_change y r a a t (update t i c) i (fun _ _ => rfl)
      (fun _ h => (update_of_ne h ..).symm)

theorem diagWidth_update (i : ι) (c : ℚ) :
    diagWidth y (update a i c) = diagWidth y a +
      (c - a i) • (unitRow (y i)).sq := by
  simpa only [update_self] using
    diagWidth_change y a (update a i c) i (fun _ h => (update_of_ne h ..).symm)

theorem diagWidth_single (i : ι) (c : ℚ) :
    diagWidth y (Pi.single i c) = c • (unitRow (y i)).sq := by
  simp [Pi.single, diagWidth_update]

theorem diagWidth_add_single (i : ι) (c : ℚ) :
    diagWidth y (a + Pi.single i c) = diagWidth y a +
      c • (unitRow (y i)).sq := by rw [diagWidth_add, diagWidth_single]

end Single

namespace C13.Marks

variable {d : ℕ} (M : Marks d) (a w a' w' t : Fin d → ℚ)

@[simp] theorem diag_zero : M.diag 0 0 = 0 := by simp [diag]

theorem diag_sub :
    M.diag (a-a') (w-w') = M.diag a w - M.diag a' w' := by
  simp only [diag, diagWidth_sub]
  exact sub_add_sub_comm ..

theorem diag_update_y (i : Fin d) (c : ℚ) :
    M.diag (update a i c) w = M.diag a w +
      (c - a i) • (unitRow (M.Y i)).sq := by
  rw [diag, diag, diagWidth_update, add_right_comm]

theorem diag_update_z (i : Fin d) (c : ℚ) :
    M.diag a (update w i c) = M.diag a w +
      (c - w i) • (unitRow (M.Z i)).sq := by
  rw [diag, diag, diagWidth_update, add_assoc]

theorem diag_add_single_y (i : Fin d) (c : ℚ) :
    M.diag (a + Pi.single i c) w = M.diag a w +
      c • (unitRow (M.Y i)).sq := by
  rw [diag, diag, diagWidth_add_single, add_right_comm]

theorem center_update_t (i : Fin d) (c : ℚ) :
    M.center a w (update t i c) = M.center a w t +
      (a i • ((unitRow (M.Y i) - c • unitRow M.vl).sq -
              (unitRow (M.Y i) - t i • unitRow M.vl).sq) +
       w i • ((unitRow (M.Z i) - c • unitRow (M.vr i)).sq -
              (unitRow (M.Z i) - t i • unitRow (M.vr i)).sq)) := by
  simp only [center, centerWidth_update_t]
  exact add_add_add_comm ..

end C13.Marks

namespace C13.Marks.Valid

variable {d : ℕ} {M : Marks d} (h : M.Valid) (a w t : Fin d → ℚ)
include h

theorem center_onSet_markers :
    (M.center a w t).onSet M.markers = M.diag a w := by
  rw [center, HMat.onSet_add, centerWidth_onSet, centerWidth_onSet] <;>
    first | rfl | simp [h]

end C13.Marks.Valid
end OAI.NumberTheory.BSD.RADCOM
