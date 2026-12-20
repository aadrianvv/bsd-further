/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs

/-!
# Marker index sets

Membership for all concrete forms of marks: positive cases by
`simp`, negatives by
`simp [h]` with
`h : M.Valid`. Also colors and equalities by
`simp [h]`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Marks

open Finset

variable {d : ℕ} (M : Marks d)

section
variable (i : Fin d) (k : Fin 4) (j : Fin d) (l : Fin 4)

theorem mem_Ys {x} : x ∈ M.Ys ↔ ∃ i, M.Y i = x := by simp [Ys]
theorem mem_Zs {x} : x ∈ M.Zs ↔ ∃ i, M.Z i = x := by simp [Zs]
theorem mem_refs {x} : x ∈ M.refs ↔ ∃ i k, M.mu i k = x := by
  simp [refs]

@[simp] theorem Zs_subset_markers : M.Zs ⊆ M.markers :=
  subset_union_right

@[simp] theorem Ys_subset_markers : M.Ys ⊆ M.markers :=
  subset_union_left

@[simp] theorem refs_subset_free : M.refs ⊆ M.free :=
  subset_union_right

@[simp] theorem free_subset_all : M.free ⊆ M.all :=
  subset_union_right

@[simp] theorem markers_subset_all : M.markers ⊆ M.all :=
  subset_union_left

@[simp] theorem Y_mem_Ys : M.Y i ∈ M.Ys :=
  (M.mem_Ys).mpr ⟨i, rfl⟩

@[simp] theorem Y_mem_markers : M.Y i ∈ M.markers :=
  M.Ys_subset_markers (M.Y_mem_Ys i)

@[simp] theorem Y_mem_all : M.Y i ∈ M.all :=
  M.markers_subset_all (M.Y_mem_markers i)

@[simp] theorem Z_mem_Zs : M.Z i ∈ M.Zs :=
  (M.mem_Zs).mpr ⟨i, rfl⟩

@[simp] theorem Z_mem_markers : M.Z i ∈ M.markers :=
  M.Zs_subset_markers (M.Z_mem_Zs i)

@[simp] theorem Z_mem_all : M.Z i ∈ M.all :=
  M.markers_subset_all (M.Z_mem_markers i)

@[simp] theorem vl_mem_free : M.vl ∈ M.free :=
  mem_union_left _ (mem_singleton_self _)

@[simp] theorem vl_mem_all : M.vl ∈ M.all :=
  M.free_subset_all (M.vl_mem_free)

@[simp] theorem mu_mem_refs : M.mu i k ∈ M.refs :=
  (M.mem_refs).mpr ⟨i, k, rfl⟩

@[simp] theorem mu_mem_free : M.mu i k ∈ M.free :=
  M.refs_subset_free (M.mu_mem_refs i k)

@[simp] theorem mu_mem_all : M.mu i k ∈ M.all :=
  M.free_subset_all (M.mu_mem_free i k)

@[simp] theorem vr_mem_refs : M.vr i ∈ M.refs :=
  (M.mem_refs).mpr ⟨i, 0, rfl⟩

@[simp] theorem vr_mem_free : M.vr i ∈ M.free :=
  M.refs_subset_free (M.vr_mem_refs i)

@[simp] theorem vr_mem_all : M.vr i ∈ M.all :=
  M.free_subset_all (M.vr_mem_free i)

end

namespace Valid

variable {M} (h : M.Valid) (i : Fin d) (k : Fin 4) (j : Fin d) (l : Fin 4)
include h

@[simp] theorem color_Y : OAI.NumberTheory.BSD.RADCOM.color (M.Y i) = .E :=
  h.color _ (M.Y_mem_all i)

@[simp] theorem color_Z : OAI.NumberTheory.BSD.RADCOM.color (M.Z i) = .E :=
  h.color _ (M.Z_mem_all i)

@[simp] theorem color_vl : OAI.NumberTheory.BSD.RADCOM.color (M.vl) = .E :=
  h.color _ (M.vl_mem_all)

@[simp] theorem color_mu : OAI.NumberTheory.BSD.RADCOM.color (M.mu i k) = .E :=
  h.color _ (M.mu_mem_all i k)

@[simp] theorem color_vr : OAI.NumberTheory.BSD.RADCOM.color (M.vr i) = .E :=
  h.color _ (M.vr_mem_all i)

@[simp] theorem vl_notMem_refs : M.vl ∉ M.refs :=
  h.notMem

@[simp] theorem markers_disjoint_free : Disjoint M.markers M.free :=
  h.disjoint

@[simp] theorem free_disjoint_markers : Disjoint M.free M.markers :=
  h.markers_disjoint_free.symm

@[simp] theorem refs_disjoint_markers : Disjoint M.refs M.markers :=
  h.free_disjoint_markers.mono_left M.refs_subset_free

@[simp] theorem markers_disjoint_refs : Disjoint M.markers M.refs :=
  h.refs_disjoint_markers.symm

@[simp] theorem Ys_disjoint_Zs : Disjoint M.Ys M.Zs :=
  h.yz

@[simp] theorem Zs_disjoint_Ys : Disjoint M.Zs M.Ys :=
  h.Ys_disjoint_Zs.symm

@[simp] theorem Y_notMem_Zs : M.Y i ∉ M.Zs :=
  disjoint_left.mp h.Ys_disjoint_Zs (M.Y_mem_Ys i)

@[simp] theorem Z_notMem_Ys : M.Z i ∉ M.Ys :=
  disjoint_left.mp h.Zs_disjoint_Ys (M.Z_mem_Zs i)

@[simp] theorem vl_notMem_markers : M.vl ∉ M.markers :=
  disjoint_left.mp h.free_disjoint_markers (M.vl_mem_free)

@[simp] theorem vr_notMem_markers : M.vr i ∉ M.markers :=
  disjoint_left.mp h.refs_disjoint_markers (M.vr_mem_refs i)

end Valid
end OAI.NumberTheory.BSD.RADCOM.C13.Marks
