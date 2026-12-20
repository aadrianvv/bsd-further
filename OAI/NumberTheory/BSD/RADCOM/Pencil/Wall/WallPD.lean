/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-! Tower widths in rational wall domains. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {A B : HMat ℕ} {s t : Finset ℕ}

namespace HMat

lemma PD.wallPD (ha : A.PD s) (hr : A.EntriesIn qReal) : A.WallPD s :=
  ⟨ha, fun i j => (ha.allowed.graded_qRat hr).mem i j⟩

lemma DP.wallPD (ha : A.DP s) : A.WallPD s := ha.toPD.wallPD ha.qReal

lemma WallPD.nonneg (ha : A.WallPD s) : 0 ≤ A := ha.toPD.nonneg

lemma WallPD.step (ha : A.WallPD s) {i} (hi : i ∈ s) {q : ℚ} (hq : 0 ≤ q) :
    (A + q • diagId {i}).WallPD s :=
  ⟨ha.toPD.step hi hq, ha.rat.add ((DP.diagId _).wallPD.rat.rat_smul q)⟩

lemma WallPD.lower (ha : A.WallPD s) :
    ∃ q : ℚ, 0 < q ∧ (A - q • diagId s).WallPD s := by
  obtain ⟨q, hq, h⟩ := ha.toPD.lower
  exact ⟨q, hq, h, ha.rat.sub ((DP.diagId _).wallPD.rat.rat_smul q)⟩

lemma WallPD.diagId (s : Finset ℕ) : (diagId s).WallPD s := (DP.diagId s).wallPD

end HMat

namespace Pen

open HMat

lemma dpDom_subset_wallDom : dpDom s ⊆ wallDom s :=
  fun _ h => (mem_dpDom.mp h).wallPD

lemma wallDom_subset_pdDom : wallDom s ⊆ pdDom s :=
  fun _ h => (mem_wallDom.mp h).toPD

lemma wall_grid (s : Finset ℕ) : Grid s (wallDom s) where
  width h := (mem_wallDom.mp h).width
  step h hi _ hq := (mem_wallDom.mp h).step hi hq
  lower h := (mem_wallDom.mp h).lower

lemma hull_wallDom (s : Finset ℕ) : hull s (wallDom s) = pdDom s := by
  apply ((pd_domain s).hull_subset wallDom_subset_pdDom).antisymm
  rw [← hull_dpDom]
  exact hull_mono s dpDom_subset_wallDom

end Pen

open Pen

lemma WallDom.MarkSlice.wall (s : Finset ℕ) :
    (rat s).MarkSlice (rat s).Valid s (wallDom s) 0 where
  width h := (mem_wallDom.mp h).width
  valid h := by rw [zero_add]; exact (mem_wallDom.mp h).valid
  sub ha hb := by
    rw [mem_wallDom] at ha hb
    exact ⟨ha.on.sub hb.on, ha.rat.sub hb.rat⟩

end OAI.NumberTheory.BSD.RADCOM
