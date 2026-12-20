/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs

/-!
# Boxes: crossings, depths, periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Band

variable (I : Band)

theorem ell_lt_logPrime (p : Nat.Primes) : I.ell < logPrime p :=
  Real.exp_lt_exp.mp ((exp_lt_two I.ell_le).trans_le (by
    rw [exp_logPrime]; exact_mod_cast p.property.two_le))

theorem one_lt_log : 1 < Real.log (2 / I.ell) := by
  rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  refine (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt ?_
  rw [lt_div_iff₀ I.ell_pos]
  linarith [I.ell_le]

theorem ell_mul_log_le_one : I.ell * Real.log (2 / I.ell) ≤ 1 := by
  rw [mul_comm, ← le_div_iff₀ I.ell_pos, ← mul_one_div 2,
    Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
    Real.log_le_sub_one_of_pos (show 0<1 / I.ell by positivity)]

end Band

namespace Box

variable (B : Box) {A : Box}

theorem h_le_allowance : B.h ≤ B.allowance :=
  le_mul_of_one_le_right B.h_nonneg B.one_lt_log.le

theorem allowance_nonneg : 0 ≤ B.allowance :=
  B.h_nonneg.trans B.h_le_allowance

theorem mass_le_allowance : B.mass ≤ B.allowance :=
  B.mass_le_h.trans B.h_le_allowance

theorem ell_mul_allowance_le : B.ell * B.allowance ≤ B.h := by
  rw [allowance, mul_left_comm]
  exact mul_le_of_le_one_right B.h_nonneg B.ell_mul_log_le_one

@[simp] theorem allowance_translate (t : ℝ) :
    (B.translate t).allowance = B.allowance := by simp [allowance]

theorem mass_le_period (p : Nat.Primes) : B.mass ≤ B.h * logPrime p :=
  mul_le_mul_of_nonneg_left (B.ell_lt_logPrime p).le B.h_nonneg

theorem lowDepth_pos (p : Nat.Primes) (s : ℝ) :
    0 < B.lowDepth p s ↔ B.h * logPrime p < s := by
  rw [lowDepth, mul_pos_iff_of_pos_right B.nuLo_pos]
  simp

variable (p : Nat.Primes) {s : ℝ}

theorem sub_le_lowDepth : (s - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p s :=
  mul_le_mul_of_nonneg_right (le_max_left ..) B.nuLo_pos.le

theorem lowDepth_le (hs : 0 ≤ s) : B.lowDepth p s ≤ s * B.nuLo :=
  mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (mul_nonneg B.h_nonneg (logPrime_pos p).le)) hs)
    B.nuLo_pos.le

theorem le_highDepth : s * B.nuHi ≤ B.highDepth p s :=
  mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg B.h_nonneg (logPrime_pos p).le))
    B.nuHi_pos.le

theorem lowDepth_le_highDepth (hs : 0 ≤ s) :
    B.lowDepth p s ≤ B.highDepth p s :=
  (B.lowDepth_le p hs).trans <|
    (mul_le_mul_of_nonneg_left B.nuLo_lt_nuHi.le hs).trans (B.le_highDepth p)

variable {p B} {d : ℝ} {C : Box}

theorem Cross.of_translate (n : ℤ) (h : A.translate (n * logPrime p) ≤ B)
    (hd : d ≤ logPrime p * min A.nuLo B.nuLo * (B.h - A.h)) :
    Cross p d B A := by
  have := logPrime_pos p
  have : 0 ≤ B.h - A.h := sub_nonneg.mpr h.2
  refine ⟨n,h,fun _ ↦ hd.trans ?_⟩
  gcongr
  exact h.1

theorem Cross.factor (h : Cross p d B A) :
    A ≤ B ∨ ∃ C ≤ B, Aligned p d C A := by
  obtain ⟨n,hle,hd⟩ := h
  by_cases hn : n = 0
  · exact .inl (by simpa [hn] using hle)
  exact .inr ⟨_,B.withBand_le hle.1,⟨n,rfl⟩,hle.2,hd hn⟩

theorem Cross.left (h : Cross p d B A) (h' : B ≤ C) : Cross p d C A := by
  have := logPrime_pos p
  obtain ⟨n,hle,hd⟩ := h
  refine ⟨n, hle.trans h', fun hn ↦ (hd hn).trans ?_⟩
  gcongr

theorem Cross.right (h : Cross p d B A) (h' : C ≤ A) : Cross p d B C := by
  have := logPrime_pos p
  have := sub_nonneg.mpr h.thick
  obtain ⟨n,hle,hd⟩ := h
  refine ⟨n, (translate_le_translate h' _).trans hle, fun hn ↦ (hd hn).trans ?_⟩
  gcongr

@[trans] theorem Cross.trans (h : Cross p d C B) (g : Cross p d B A) :
    Cross p d C A := by
  have := logPrime_pos p
  have hab := g.thick
  have hbc := h.thick
  obtain ⟨n,hb,hd⟩ := h
  by_cases hn : n = 0
  · exact g.left (by simpa [hn] using hb)
  obtain ⟨m,ha,hc⟩ := g
  by_cases hm : m = 0
  · exact Cross.right ⟨n,hb,hd⟩ (by simpa [hm] using ha)
  have hac := translate_le_translate ha (n * logPrime p)
  refine ⟨m+n, ?_, fun _ ↦ ?_⟩
  · rw [Int.cast_add, add_mul, ← translate_translate]
    exact hac.trans hb
  · rw [Int.cast_add, add_mul, ← Band.translate_translate]
    rcases min_choice A.nuLo
      ((A.band.translate (m * logPrime p)).translate (n * logPrime p)).nuLo with H | H <;> rw [H]
    · refine (hc hm).trans ?_
      have := sub_nonneg.mpr hab
      gcongr
      exact min_le_left ..
    · refine (hd hn).trans ?_
      have := sub_nonneg.mpr hbc
      gcongr
      exact min_le_of_right_le (Band.nuLo_le_nuLo hac.1)

section families

variable {ι κ : Type*} {X : ι → Box} {Y : κ → Box}

namespace Split

variable (h : B.Split X)
include h

theorem le (i : ι) : X i ≤ B := ⟨h.part.le i, (h.thick i).le⟩

theorem disj : Pairwise fun i j ↦ (X i).band.Disj (X j).band := h.part.disj

variable [Fintype ι]

theorem sum_ell : ∑ i, (X i).ell = B.ell := h.part.sum_ell

theorem sum_mass : ∑ i, (X i).mass = B.mass := by
  simp only [mass, h.thick, ← Finset.mul_sum, h.sum_ell]

end Split

theorem split_withBand {f : ι → Band} (q : B.band.Subdivision f) :
    B.Split (fun i ↦ B.withBand (f i)) :=
  ⟨q, fun _ ↦ rfl⟩

theorem exists_split_fine (B : Box) {δ : ℝ} (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), B.Split X ∧ ∀ i, (X i).ell ≤ δ :=
  let ⟨_,inst,_,q,hm⟩ := B.exists_subdivision_fine hd
  ⟨_,inst,_,split_withBand q,hm⟩

theorem exists_split_mem (ble : A.band ≤ B.band) (hh : A.h = B.h) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), B.Split X ∧ ∃ i, X i = A :=
  let ⟨_,inst,_,q,i,e⟩ := Band.exists_subdivision_mem ble
  ⟨_,inst,_,split_withBand q,i,Box.ext e hh.symm⟩

variable {t : ℝ}

namespace Period

variable (h : Period p t X)
include h

theorem disj : Pairwise fun i j ↦ (X i).band.Disj (X j).band :=
  let ⟨_,q⟩ := h.exists_part
  q.disj

theorem nonempty : Nonempty ι :=
  let ⟨_,q⟩ := h.exists_part
  q.nonempty (lt_add_of_pos_right _ (logPrime_pos p))

theorem nonneg : 0 ≤ t :=
  let ⟨i⟩ := h.nonempty
  (X i).h_nonneg.trans (h.thick i).le

theorem resize {z : ℝ} (hz : 0 ≤ z) : Period p z (fun i ↦ (X i).band.box z) :=
  ⟨h.exists_part, fun _ ↦ max_eq_left hz⟩

variable [Fintype ι]

theorem sum_ell : ∑ i, (X i).ell = logPrime p := by
  obtain ⟨x,q⟩ := h.exists_part
  simpa using q.sum_ell (le_add_of_nonneg_right (logPrime_pos p).le)

theorem sum_mass : ∑ i, (X i).mass = t * logPrime p := by
  simp only [mass, h.thick, ← Finset.mul_sum, h.sum_ell]

end Period

theorem period_box {x : ℝ} {f : ι → Band} (q : Band.Partition x (x+logPrime p) f)
    (ht : 0 ≤ t) : Period p t (fun i ↦ (f i).box t) :=
  ⟨⟨_,q⟩, fun _ ↦ max_eq_left ht⟩

theorem exists_period_start (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Period p B.h X ∧
      (∃ i, X i = B) ∧ ∀ i, B.lo ≤ (X i).lo :=
  have h := B.ell_lt_logPrime p
  let ⟨_,inst,_,q,i,e⟩ := Band.exists_partition_mem
    (I := B.band) (b := B.lo + logPrime p) le_rfl (by dsimp [Band.ell] at h; linarith)
  ⟨_,inst,_,period_box q B.h_nonneg,
    ⟨i,Box.ext e (max_eq_left B.h_nonneg)⟩,q.lo_ge⟩

theorem exists_period_mem (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Period p B.h X ∧ ∃ i, X i = B :=
  let ⟨_,inst,_,q,i,_⟩ := B.exists_period_start p
  ⟨_,inst,_,q,i⟩

theorem extend_period [Finite ι] (disj : Pairwise fun i j ↦ (X i).band.Disj (X j).band)
    {x : ℝ} (lo : ∀ i, x ≤ (X i).lo) (hi : ∀ i, (X i).hi ≤ x + logPrime p)
    (ht : 0 ≤ t) (thick : ∀ i, (X i).h = t) :
    ∃ (κ : Type) (_ : Fintype κ) (Y : κ → Box), Period p t (Sum.elim X Y) := by
  obtain ⟨κ,inst,g,q⟩ := Band.extend disj lo hi
  refine ⟨κ, inst, fun i ↦ (g i).box t, ⟨x,?_⟩, ?_⟩
  · convert q using 1
    funext i
    cases i <;> rfl
  · rintro (i|i)
    · exact thick i
    · exact max_eq_left ht

theorem Split.extend_period [Finite ι] (g : B.Split X) (p : Nat.Primes) :
    ∃ (κ : Type) (_ : Fintype κ) (Y : κ → Box), Period p B.h (Sum.elim X Y) := by
  refine Box.extend_period g.disj g.part.lo_ge (fun i ↦ (g.part.hi_le i).trans ?_)
    B.h_nonneg g.thick
  have h := B.ell_lt_logPrime p
  dsimp [Band.ell] at h
  linarith

end families

end Box
end OAI.NumberTheory.BSD.RADCOM
