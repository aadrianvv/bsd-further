/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

import OAI.NumberTheory.HeckeWeil.E1.Zeros

/-! Peeling zeros on dyadic disks. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Complex Metric Filter Set
open scoped Topology Classical

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def normxi (s : ℂ) := xi K s / pole K

abbrev Spectrum := Σ z : ℂ, Fin (analyticOrderNatAt (normxi K) z)

lemma pole_ne : (pole K : ℂ) ≠ 0 := by exact_mod_cast (pole_positive K).ne'

lemma normxi_entire : Differentiable ℂ (normxi K) :=
  (xi_entire K).div_const _

lemma normxi_zero : normxi K 0 = 1 := by
  rw [normxi, ← xi_symm, sub_zero, xi_one, div_self (pole_ne K)]

private def rootEquiv (K : Type*) [Field K] [NumberField K] :
    Spectrum K ≃ HeckeWeil.E1.Root (normxi K) where
  toFun w := ⟨w.1,w.2⟩
  invFun r := ⟨r.val,r.idx⟩
  left_inv := fun ⟨_,_⟩ => rfl
  right_inv := fun ⟨_,_⟩ => rfl

private lemma normxiEntire : HeckeWeil.E1.Entire (normxi K) :=
  ⟨normxi_entire K, ⟨0, by simp [normxi_zero]⟩⟩

lemma order_cast (z : ℂ) :
    (analyticOrderNatAt (normxi K) z : ℕ∞) = analyticOrderAt (normxi K) z :=
  Nat.cast_analyticOrderNatAt ((normxiEntire K).finite_ord z)

variable {K}

namespace Spectrum
variable (w : Spectrum K)
abbrev z := w.1

lemma root : xi K w.z = 0 :=
  (div_eq_zero_iff.mp (HeckeWeil.E1.Root.zero ((rootEquiv K) w))).resolve_right (pole_ne K)

lemma strip : w.z.re ∈ Ioo (0 : ℝ) 1 := zeros_strip K w.root

lemma ne : w.z ≠ 0 := fun e ↦ (by simpa [e] using w.strip.1)

def sheet (s : ℂ) := (s - w.z) / (-w.z)

omit [IsGalois ℚ K] in
lemma sheet_diff (s : ℂ) : HasDerivAt w.sheet (1 / -w.z) s :=
  ((hasDerivAt_id' s).sub_const w.z).div_const _

omit [IsGalois ℚ K] in
lemma sheet_entire : Differentiable ℂ w.sheet := fun s ↦ (w.sheet_diff s).differentiableAt

lemma sheet_nz {s : ℂ} (h : s ≠ w.z) : w.sheet s ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h) (neg_ne_zero.mpr w.ne)

lemma sheet_order (s : ℂ) : analyticOrderAt w.sheet s = if s = w.z then 1 else 0 := by
  split
  · apply (w.sheet_entire.analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [sheet, *]
    · rw [(w.sheet_diff s).deriv]
      exact div_ne_zero one_ne_zero (neg_ne_zero.mpr w.ne)
  · exact analyticOrderAt_eq_zero.mpr (.inr (w.sheet_nz ‹_›))

end Spectrum

def missing (S : Finset (Spectrum K)) (s : ℂ) : ℕ∞ :=
  ∑ n, if (⟨s,n⟩ : Spectrum K) ∈ S then 0 else 1

omit [IsGalois ℚ K] in
lemma missing_step {S : Finset (Spectrum K)} {w : Spectrum K}
    (h : w ∉ S) (s : ℂ) :
    missing S s = (if s = w.z then 1 else 0) + missing (insert w S) s := by
  have h1 : (if s = w.z then 1 else 0 : ℕ∞) = ∑ n, if (⟨s,n⟩ : Spectrum K) = w then 1 else 0 := by
    split
    · obtain ⟨z,n⟩ := w
      obtain rfl : s = z := ‹_›
      simp
    · symm; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (fun e ↦ ‹¬ s = w.z› (congrArg Sigma.fst e))
  rw [h1, missing, missing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases e : (⟨s,n⟩ : Spectrum K) = w <;> simp [e,h]

structure Residual (S : Finset (Spectrum K)) (g : ℂ → ℂ) : Prop where
  hd : Differentiable ℂ g
  factor (s) : normxi K s = (∏ w ∈ S, w.sheet s) * g s
  ord (s) : analyticOrderAt g s = missing S s

omit [IsGalois ℚ K] in
private lemma missing_eq_card (S : Finset (Spectrum K)) (s : ℂ) :
    missing S s = ((HeckeWeil.E1.Root.atVal (normxi K) s) \
      S.map (rootEquiv K).toEmbedding).card := by
  let e : Fin (analyticOrderNatAt (normxi K) s) ↪ Spectrum K :=
    ⟨fun n => ⟨s,n⟩, fun i j h => by cases h; rfl⟩
  have he : HeckeWeil.E1.Root.atVal (normxi K) s = (Finset.univ.map e).map
      (rootEquiv K).toEmbedding := by rw [Finset.map_map]; rfl
  rw [he, ← Finset.map_sdiff, Finset.sdiff_eq_filter, Finset.filter_map,
    Finset.card_map, Finset.card_map, Finset.natCast_card_filter, missing]
  apply Finset.sum_congr rfl
  intro i _
  change (if e i ∈ S then 0 else 1) = if e i ∉ S then 1 else 0
  split <;> simp_all

lemma peel (S : Finset (Spectrum K)) : ∃ g, Residual S g := by
  obtain ⟨g, hg, fac, ord⟩ := (normxiEntire K).factor (S.map (rootEquiv K).toEmbedding)
  let c := ∏ w ∈ S, -w.z
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => neg_ne_zero.mpr w.ne
  refine ⟨fun s => c * g s, hg.diff.const_mul c, fun s => ?_, fun s => ?_⟩
  · rw [fac, Finset.prod_map]
    simp only [Spectrum.sheet, Finset.prod_div_distrib]
    change (∏ w ∈ S, (s - w.z)) * g s =
      ((∏ w ∈ S, (s - w.z)) / c) * (c * g s)
    rw [← mul_assoc, div_mul_cancel₀ _ hc]
  · have h₀ : analyticOrderAt (fun _ : ℂ => c) s = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hc)
    change analyticOrderAt ((fun _ : ℂ => c) * g) s = _
    rw [analyticOrderAt_mul analyticAt_const (hg.diff.analyticAt s), h₀, zero_add,
      ← Nat.cast_analyticOrderNatAt (hg.finite_ord s), ord, missing_eq_card]

variable {S : Finset (Spectrum K)} {g : ℂ → ℂ}

lemma Residual.zero (h : Residual S g) : g 0 = 1 := by
  rw [← normxi_zero K, h.factor, Finset.prod_eq_one, one_mul]
  intro w _
  rw [Spectrum.sheet, zero_sub, div_self (neg_ne_zero.mpr w.ne)]

variable (K)

lemma peel_bound : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (S : Finset (Spectrum K)) (g : ℂ → ℂ),
    (∀ w ∈ S, ‖w.z‖ ≤ 2^j) → Residual S g →
    (S.card : ℝ) ≤ C * bill j ∧
      ∀ s, ‖s‖ ≤ 2^j → ‖g s‖ ≤ Real.exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := growth K
  let D := |Real.log (pole K)|
  let C := A+D
  have hp := pole_positive K
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C, add_pos_of_pos_of_nonneg hA hD, fun j S g hS hg ↦ ?_⟩
  have hj := one_le_bill j
  have hx : 0 < (2 : ℝ)^j := by positivity
  have hnorm (z) (hz : ‖z‖ = 4 * 2^j) : ‖normxi K z‖ ≤ Real.exp (C * bill j) := by
    rw [normxi, norm_div, norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    refine (h j z hz.le).trans ?_
    rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
    cash unfold [C, D]
  have hb (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
      ‖g s‖ ≤ Real.exp (C * bill j - S.card) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (4 * 2^j)) isBounded_ball
      hg.hd.diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (by cash)))
    rw [frontier_ball _ (by positivity)]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ (hnorm z hz)
    rw [hg.factor, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_one (S.card : ℝ), Real.exp_nat_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun w hw ↦ ?_
    refine Real.exp_one_lt_d9.le.trans ?_
    rw [Spectrum.sheet, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr w.ne)]
    cash [norm_sub_norm_le z w.z, hS w hw]
  constructor
  · have h0 := hb 0 (by simp)
    rw [hg.zero, norm_one, Real.one_le_exp_iff] at h0
    exact sub_nonneg.mp h0
  · intro s hs
    exact (hb s hs).trans (Real.exp_le_exp.mpr (by cash))

lemma spectrum_finite (j : ℕ) : {w : Spectrum K | ‖w.z‖ ≤ 2^j}.Finite := by
  simpa [rootEquiv, Spectrum.z, Set.preimage_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using
    ((normxiEntire K).finite (isCompact_closedBall (0 : ℂ) (2^j))).preimage_embedding (rootEquiv K).toEmbedding

def packet (j : ℕ) := (spectrum_finite K j).toFinset

variable {K}

@[simp] lemma mem_packet {j : ℕ} {w : Spectrum K} :
    w ∈ packet K j ↔ ‖w.z‖ ≤ 2^j := Finite.mem_toFinset _

lemma Residual.nz {j : ℕ} (h : Residual (packet K j) g) (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
    g s ≠ 0 := by
  intro he
  have ho := analyticOrderAt_ne_zero.mpr ⟨h.hd.analyticAt s, he⟩
  rw [h.ord] at ho
  simp [missing, Spectrum.z, hs] at ho

variable (K)

lemma packet_mono : Monotone (packet K) := by
  intro i j h w hw
  exact mem_packet.mpr ((mem_packet.mp hw).trans (pow_le_pow_right₀ (by norm_num) h))

lemma packet_top : Tendsto (packet K) atTop atTop := by
  refine tendsto_atTop.mpr fun S ↦ ?_
  exact S.eventually_all.mpr fun w _ ↦ by
    simp only [mem_packet]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)
lemma packet_card : ∃ C : ℝ, 0 < C ∧ ∀ j, ((packet K j).card : ℝ) ≤ C * bill j := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine ⟨C,hC,fun j ↦ ?_⟩
  obtain ⟨g,hg⟩ := peel (packet K j)
  exact (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) hg).1

lemma countable_spectrum : Countable (Spectrum K) := by
  let : Countable (HeckeWeil.E1.Root (normxi K)) := (normxiEntire K).countable
  exact (rootEquiv K).injective.countable

end OAI.NumberTheory.RankCircuits.Zeta
