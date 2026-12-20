/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ReadingOps

/-!
# Generic literal inclusion transfer

For admissible matrices we have image and kernel inclusion transfer,
including inclusions in finite sums of images / from finite intersections
of kernels. Indeed pairings read the inclusion purely by rank comparison.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat
variable {X Y Z : Mold}

lemma range_copair (A : X.Mat Z) (B : Y.Mat Z) (D : ℕ) :
    LinearMap.range ((A.copair B) D).mulVecLin =
      LinearMap.range (A D).mulVecLin ⊔ LinearMap.range (B D).mulVecLin := by
  change LinearMap.range (Matrix.fromCols (A D) (B D)).mulVecLin = _
  ext x
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec]
    exact ⟨_, ⟨_,rfl⟩, _, ⟨_,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, Matrix.fromCols_mulVec_sumElim ..⟩

lemma mulVec_pair_eq_zero (A : X.Mat Y) (B : X.Mat Z) (D : ℕ) (x) :
    ((A.pair B) D).mulVec x = 0 ↔ (A D).mulVec x = 0 ∧ (B D).mulVec x = 0 := by
  change (Matrix.fromRows (A D) (B D)).mulVec x = 0 ↔ _
  simp [Matrix.fromRows_mulVec, funext_iff]

lemma rank_eq_of_ker_eq (A : X.Mat Y) (B : X.Mat Z) (D : ℕ)
    (h : ∀ x, (A D).mulVec x = 0 ↔ (B D).mulVec x = 0) :
    (A D).rank = (B D).rank := by
  have k : LinearMap.ker (A D).mulVecLin = LinearMap.ker (B D).mulVecLin := by
    ext x; exact h x
  unfold Matrix.rank
  apply add_right_cancel (b := Module.finrank KB (LinearMap.ker (A D).mulVecLin))
  rw [LinearMap.finrank_range_add_finrank_ker, k, LinearMap.finrank_range_add_finrank_ker]

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Reading
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open Mold Filter Topology

variable {W : Coh} {ob : Mold → Prop} {adm : {X Y : Mold} → X.Mat Y → Prop}
variable (R : W.Reading ob @adm)
variable {X Y Z T : Mold}
variable [Domains ob @adm] [W.Strict]

lemma im_le {A : X.Mat Z} {B : Y.Mat Z} (a : adm A) (b : adm B)
    (h : ∀ᶠ D in divFilter, LinearMap.range (A D).mulVecLin ≤ LinearMap.range (B D).mulVecLin) :
    (R.map A).im ≤ (R.map B).im := by
  have e : len (R.map (B.copair A)) = len (R.map B) := by
    apply R.len_eq_len (Domains.copair b a) b rfl
    filter_upwards [h] with D le
    rw [Matrix.rank, Matrix.rank, Mat.range_copair, sup_of_le_left le]
  rwₒ [R.map_copair b a, ← len_im, im_copair] at e
  exact sup_eq_left.mp (eq_of_len_eq le_sup_left e.symm).symm

lemma ker_le {A : X.Mat Y} {B : X.Mat Z} (a : adm A) (b : adm B)
    (h : ∀ᶠ D in divFilter, ∀ x, (A D).mulVec x = 0 → (B D).mulVec x = 0) :
    (R.map A).ker ≤ (R.map B).ker := by
  have e : len (R.map (A.pair B)) = len (R.map A) := by
    apply R.len_eq_len (Domains.pair a b) a rfl
    filter_upwards [h] with D le
    exact Mat.rank_eq_of_ker_eq _ _ _ fun x => by
      rw [Mat.mulVec_pair_eq_zero]
      exact and_iff_left_of_imp (le x)
  have k : len (R.map (A.pair B)).ker = len (R.map A).ker := by
    apply add_left_cancel (a := len (R.map (A.pair B)))
    rw [len_add_ker, e, len_add_ker, map_src, map_src]
  rwₒ [R.map_pair a b, ker_pair] at k
  exact inf_eq_left.mp (eq_of_len_eq inf_le_left k)

lemma mono_map {A : X.Mat Y} (a : adm A)
    (h : ∀ᶠ D in divFilter, ∀ x, (A D).mulVec x = 0 → (X.id D).mulVec x = 0) :
    (R.map A).Mono := by
  have x := Domains.src a
  have k := R.ker_le a (Domains.id x) h
  rw [R.map_id x, ker_id] at k
  exact le_bot_iff.mp k

lemma epi_map {A : X.Mat Y} (a : adm A)
    (h : ∀ᶠ D in divFilter,
      LinearMap.range (Y.id D).mulVecLin ≤ LinearMap.range (A D).mulVecLin) :
    (R.map A).Epi := by
  have y := Domains.tgt a
  have k := R.im_le (Domains.id y) a h
  rw [R.map_id y, im_id] at k
  exact (im_le_full _).antisymm (by rwa [map_tgt])

/-! ## Finite families -/

variable {ι : Type*} {M : ι → Mold}

lemma exists_range_sup (y : ob Y)
    (s : Finset ι) (A : (i : ι) → (M i).Mat Y) (a : ∀ i ∈ s, adm (A i)) :
    ∃ Z : Mold, ∃ B : Z.Mat Y, adm B ∧
      (∀ D, LinearMap.range (B D).mulVecLin =
        s.sup (fun i => LinearMap.range (A i D).mulVecLin)) ∧
      (R.map B).im = s.sup (fun i => (R.map (A i)).im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Y, 0, Domains.zero y y rfl, ?_, ?_⟩
    · simp
    · simp [R.map_zero y y rfl]
  | insert i s hi ih =>
    obtain ⟨Z,B,b,h,k⟩ := ih (fun j hj => a j (Finset.mem_insert_of_mem hj))
    have ai := a i (Finset.mem_insert_self ..)
    refine ⟨_, (A i).copair B, Domains.copair ai b, ?_, ?_⟩
    · intro D
      rw [Finset.sup_insert, Mat.range_copair, h]
    · rwₒ [Finset.sup_insert, R.map_copair ai b, im_copair, k]

lemma im_le_sup (s : Finset ι) (A : (i : ι) → (M i).Mat Y)
    (a : ∀ i ∈ s, adm (A i)) {B : X.Mat Y} (b : adm B)
    (h : ∀ᶠ D in divFilter, LinearMap.range (B D).mulVecLin ≤
      s.sup (fun i => LinearMap.range (A i D).mulVecLin)) :
    (R.map B).im ≤ s.sup (fun i => (R.map (A i)).im) := by
  obtain ⟨Z,C,c,r,k⟩ := R.exists_range_sup (Domains.tgt b) s A a
  rw [← k]
  apply R.im_le b c
  simpa only [r]

end OAI.NumberTheory.BSD.RADCOM.Coh.Reading
