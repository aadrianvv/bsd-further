/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.PDExtend

/-!
# Mixed domain manipulations
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

namespace HMat
variable {A : HMat ℕ} {s : Finset ℕ}

theorem Width.onSet (h : A.Width s) (t : Set ℕ) : (A.onSet t).Width s :=
  ⟨h.allowed.onSet t, h.on.onSet t⟩

theorem Graded.onSet_width (h : A.Allowed) (t : Finset ℕ) : (A.onSet t).Width t :=
  ⟨h.onSet _, on_onSet_coe ..⟩

theorem Step.onSet (h : A.Step) (t : Set ℕ) : (A.onSet t).Step := by
  obtain ⟨_, _, _, hu, hq, rfl⟩ := h
  rw [onSet_rat_smul, onSet_sq]
  exact (hu.colsOn t).step.rat_smul hq.le

end HMat

namespace mixedDom

open HMat
open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {T T' A B : HMat ℕ}

theorem upper_block (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u))
    (h : A.onSet m ≤ B.onSet m) : B ∈ mixedDom m u T :=
  ⟨hb, ha.2.of_onSet_le (by simpa using h)⟩

theorem upper (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u)) (h : A ≤ B) :
    B ∈ mixedDom m u T :=
  upper_block ha hb (onSet_mono _ h)

theorem change (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u))
    (he : B.onSet m = A.onSet m) : B ∈ mixedDom m u T :=
  upper_block ha hb he.ge

theorem add_block (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u))
    (h : 0 ≤ B.onSet m) : A + B ∈ mixedDom m u T :=
  upper_block ha (ha.1.add hb) (by simpa using h)

theorem add (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u))
    (h : 0 ≤ B) : A + B ∈ mixedDom m u T :=
  add_block ha hb (onSet_nonneg _ h)

theorem add_step (ha : A ∈ mixedDom m u T) (hb : B.Step)
    (h : B.On (m ∪ u)) : A + B ∈ mixedDom m u T :=
  add ha (hb.width h) hb.nonneg

theorem twist (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u))
    (hz : B.onSet m = 0) : A + B ∈ mixedDom m u T :=
  add_block ha hb hz.ge

theorem twist_iff (hb : B.Width (m ∪ u)) (hz : B.onSet m = 0) :
    A + B ∈ mixedDom m u T ↔ A ∈ mixedDom m u T := by
  refine ⟨fun h => ?_, fun h => twist h hb hz⟩
  simpa using twist h hb.neg (by simp [hz])

theorem add_free (ha : A ∈ mixedDom m u T) (h : Disjoint m u)
    (hb : B.Width u) : A + B ∈ mixedDom m u T :=
  twist ha (hb.mono subset_union_right) (hb.on.onSet_eq_zero h.symm)

theorem antitone_block (h : T.onSet m ≤ T'.onSet m) :
    mixedDom m u T' ⊆ mixedDom m u T :=
  fun _ ha => ⟨ha.1, ha.2.of_onSet_le (by rw [onSet_sub, onSet_sub]; exact sub_le_sub le_rfl h)⟩

theorem antitone (m u : Finset ℕ) : Antitone (mixedDom m u) :=
  fun _ _ h => antitone_block (onSet_mono _ h)

theorem mono_supp (h : m ∪ u ⊆ m ∪ s) :
    mixedDom m u T ⊆ mixedDom m s T :=
  fun _ ha => ⟨ha.1.mono h, ha.2⟩

theorem mono_free (h : u ⊆ s) :
    mixedDom m u T ⊆ mixedDom m s T :=
  mono_supp (Finset.union_subset_union Finset.Subset.rfl h)

theorem onSet_markers (ha : A ∈ mixedDom m u T) (s : Finset ℕ) :
    A.onSet m ∈ mixedDom m s T :=
  ⟨(ha.1.allowed.onSet_width _).mono subset_union_left,
    ha.2.of_onSet_eq (by simp)⟩

theorem lower_along (ha : A ∈ mixedDom m u T) (hb : B.Width (m ∪ u)) :
    ∃ q : ℚ, 0 < q ∧ A - q • B ∈ mixedDom m u T := by
  obtain ⟨q, hq, h⟩ := ha.2.exists_sub_rat_smul B
  exact ⟨q, hq, ha.1.sub (hb.rat_smul q), by rwa [sub_right_comm]⟩

theorem lower (ha : A ∈ mixedDom m u T) :
    ∃ q : ℚ, 0 < q ∧ A - q • diagId (m ∪ u) ∈ mixedDom m u T :=
  lower_along ha (Width.diagId _)

theorem tail_add (ht : T.Width (m ∪ u)) {q : ℚ} (hq : 0 < q) :
    T + q • diagId m ∈ mixedDom m u T := by
  refine ⟨ht.add (((Width.diagId _).rat_smul q).mono subset_union_left), ?_⟩
  rw [add_sub_cancel_left]
  exact (posDefOn_diagId _).rat_smul hq

open Filter

theorem eventually_le_diagId (ha : A.On s) :
    ∀ᶠ q : ℚ in atTop, A ≤ q • diagId s := by
  obtain ⟨t, -, ht⟩ := (posDefOn_diagId _).exists_le_rat_smul (on_diagId _) ha
  exact (eventually_ge_atTop t).mono fun q hq =>
    ht.trans (smul_le_smul_of_nonneg_right hq (diagId_nonneg _))

theorem eventually_marker (m u) (T) :
    ∀ᶠ q : ℚ in atTop, q • diagId m ∈ mixedDom m u T := by
  filter_upwards [eventually_le_diagId ((on_onSet_coe T m).add (on_diagId m))] with q hq
  refine ⟨((Width.diagId _).rat_smul q).mono subset_union_left, ?_⟩
  apply (posDefOn_diagId m).of_onSet_le
  rw [onSet_sub, (on_diagId _).onSet_eq, ((on_diagId _).rat_smul q).onSet_eq]
  exact le_sub_iff_add_le'.mpr hq

theorem eventually_diagId (m u) (T) :
    ∀ᶠ q : ℚ in atTop, q • diagId (m ∪ u) ∈ mixedDom m u T := by
  filter_upwards [eventually_marker m u T, eventually_ge_atTop 0] with q h hq
  exact upper h ((Width.diagId _).rat_smul q)
    (smul_le_smul_of_nonneg_left (diagId_mono subset_union_left) hq)

theorem nonempty (m u) (T) : (mixedDom m u T).Nonempty :=
  let ⟨_,h⟩ := (eventually_marker m u T).exists; ⟨_,h⟩

theorem tail_minus (ht : T.Width (m ∪ u)) (h : Disjoint m u)
    {q : ℚ} (hq : 0 < q) (r : ℚ) :
    T + q • diagId m - r • diagId u ∈ mixedDom m u T := by
  rw [sub_eq_add_neg]
  exact add_free (tail_add ht hq) h ((Width.diagId _).rat_smul r).neg

theorem exists_tail_minus_le (ha : A ∈ mixedDom m u T) (ht : T.On (m ∪ u)) :
    ∃ q r : ℚ, 0 < q ∧ 0 < r ∧ T + q • diagId m - r • diagId u ≤ A := by
  obtain ⟨q, hq, h⟩ := ha.2.exists_sub_rat_smul (diagId m)
  obtain ⟨r, hr, h⟩ := h.extend_nonneg ((ha.1.on.sub ht).sub
    (((on_diagId _).mono subset_union_left).rat_smul q))
  refine ⟨q, r, hq, hr, sub_nonneg.mp ?_⟩
  convert h using 1
  abel

section Products

variable {n v : Finset ℕ}

theorem _root_.OAI.NumberTheory.BSD.RADCOM.HMat.On.onSet_union_left {ι : Type} [DecidableEq ι]
    {A : HMat ι} {s n : Finset ι} (ha : A.On s) (hd : Disjoint s n) (m) :
    A.onSet (m ∪ n : Finset ι) = A.onSet m := by
  rw [← ha.onSet_eq, onSet_onSet, onSet_onSet, Finset.coe_union, Set.inter_union_distrib_left,
    Set.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_coe.mpr hd), Set.union_empty]

theorem add_union (hd : Disjoint (m ∪ u) (n ∪ v))
    (ht : T.On (m ∪ u)) (ht' : T'.On (n ∪ v))
    (ha : A ∈ mixedDom m u T) (hb : B ∈ mixedDom n v T') :
    A+B ∈ mixedDom (m ∪ n) (u ∪ v) (T+T') := by
  constructor
  · rw [Finset.union_union_union_comm]
    exact (ha.1.mono subset_union_left).add (hb.1.mono subset_union_right)
  · rw [add_sub_add_comm, ← posDefOn_onSet_self, onSet_add,
      (ha.1.on.sub ht).onSet_union_left (hd.mono_right subset_union_left),
      show (B-T').onSet (m ∪ n : Finset ℕ) = (B-T').onSet n from by rw [Finset.union_comm,
        (hb.1.on.sub ht').onSet_union_left (hd.symm.mono_right subset_union_left)]]
    exact ha.2.onSet_self.add_union hb.2.onSet_self (on_onSet_coe ..) (on_onSet_coe ..)

theorem exists_add_union_le (hd : Disjoint (m ∪ u) (n ∪ v))
    (hmu : Disjoint m u) (hnv : Disjoint n v)
    (ht : T.Width (m ∪ u)) (ht' : T'.Width (n ∪ v))
    (ha : A ∈ mixedDom (m ∪ n) (u ∪ v) (T+T')) :
    ∃ B ∈ mixedDom m u T, ∃ C ∈ mixedDom n v T', B + C ≤ A := by
  have hT : (T+T').On ((m ∪ n) ∪ (u ∪ v)) := by
    rw [Finset.union_union_union_comm]
    exact (ht.on.mono subset_union_left).add (ht'.on.mono subset_union_right)
  obtain ⟨q,r,hq,-,h⟩ := exists_tail_minus_le ha hT
  refine ⟨_,tail_minus ht hmu hq r,_,tail_minus ht' hnv hq r,?_⟩
  have hmn : Disjoint m n := hd.mono subset_union_left subset_union_left
  have huv : Disjoint u v := hd.mono subset_union_right subset_union_right
  rwa [sub_add_sub_comm, add_add_add_comm, ← smul_add, ← smul_add,
    ← diagId_union hmn, ← diagId_union huv]

end Products

theorem mem_empty_left :
    A ∈ mixedDom ∅ u T ↔ A.Width u := by
  have : (A-T).PosDefOn ∅ :=
    (posDefOn_diagId ∅).of_onSet_eq (by simp)
  simp [mem_mixedDom, this]

theorem mem_empty_right :
    A ∈ mixedDom m ∅ T ↔ A.Width m ∧ (A-T).PosDefOn m := by
  simp [mem_mixedDom]

theorem mem_zero :
    A ∈ mixedDom m u 0 ↔ A.Width (m ∪ u) ∧ A.PosDefOn m := by
  simp [mem_mixedDom]

theorem eventually_mem (ha : A ∈ mixedDom m u T) :
    ∀ᶠ B in nhds A, B.Width (m ∪ u) → B ∈ mixedDom m u T := by
  have he : Tendsto (fun B => B-T) (nhds A) (nhds (A-T)) :=
    tendsto_id.sub tendsto_const_nhds
  exact (he.eventually ha.2.eventually).mono fun _ hp hw => ⟨hw,hp⟩

end mixedDom
end OAI.NumberTheory.BSD.RADCOM
