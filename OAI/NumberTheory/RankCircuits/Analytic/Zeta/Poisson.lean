/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Period
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Poisson summation for the lattices and Gaussians used here.
We prove the inequality via Bessel applied to the periodized half-kernel,
and will invoke symmetry for the identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι]

def qf (x : ι → ℝ) := ∑ i, (x i)^2

def gau (a : ℝ) (x : ι → ℝ) := exp (-π * a * qf x)

lemma integral_gau (a : ℝ) :
    (∫ x : ι → ℝ, gau a x) = (√(1/a))^(Fintype.card ι) := by
  simp_rw [gau, qf, neg_mul π, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : ι) (x : ℝ) ↦
    exp (-(π * a) * x^2))]
  simp_rw [integral_gaussian, show π / (π*a) = 1/a by rw [← div_div, div_self Real.pi_ne_zero]]
  rw [Finset.prod_const, Finset.card_univ]

lemma int_gau {a : ℝ} (ha : 0 < a) : Integrable (gau (ι := ι) a) := by
  by_contra hn
  have : 0 < (∫ x : ι → ℝ, gau a x) := by rw [integral_gau]; positivity
  exact this.ne' (integral_undef hn)

lemma gau_pos (a : ℝ) (x : ι → ℝ) : 0 < gau a x := Real.exp_pos _

lemma gau_corr (y : ι → ℝ) (x) :
    gau 2 (x+y) * gau 2 x = gau 4 (x + (1/2 : ℝ) • y) * gau 1 y := by
  unfold gau qf
  rw [← exp_add, ← exp_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma integral_corr (y : ι → ℝ) :
    (∫ x, gau 2 (x+y) * gau 2 x) = (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  simp_rw [gau_corr]
  rw [integral_mul_const, integral_add_right_eq_self, integral_gau,
    show √(1/4) = 1/2 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]

/-- Plane wave. -/
def wave (y x : ι → ℝ) :=
  Complex.exp (2 * π * Complex.I * (y ⬝ᵥ x))

lemma wave_shift (y x z : ι → ℝ) :
    wave y (x + z) = wave y x * wave y z := by
  rw [wave, wave, wave, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_norm (y x : ι → ℝ) : ‖wave y x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

lemma wave_cont (y : ι → ℝ) : Continuous (wave y) := by
  unfold wave dotProduct
  fun_prop

lemma wave_sub (y z x : ι → ℝ) :
    wave y x * conj (wave z x) = wave (y-z) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_add, sub_eq_add_neg, add_dotProduct, map_ofNat]

lemma wave_integer {y x : ι → ℝ} (h : ∃ n : ℤ, y ⬝ᵥ x = n) : wave y x = 1 := by
  obtain ⟨n,hn⟩ := h
  rw [wave, hn, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_half {y : ι → ℝ} (hy : y ≠ 0) : ∃ z, wave y z = -1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact hy (funext h)
  refine ⟨Pi.single i (1/2 / y i), ?_⟩
  rw [wave, dotProduct_single, mul_div_cancel₀ _ hi, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1; ring

lemma wave_gau (y : ι → ℝ) :
    ‖∫ x, (gau 2 x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  let b : ℂ := π * 2
  let c (i : ι) : ℂ := -(2 * π * Complex.I) * y i
  have e (x : ι → ℝ) : (gau 2 x : ℂ) * conj (wave y x) =
      Complex.exp (-b * ∑ i, (x i : ℂ)^2 + ∑ i, c i * x i) := by
    simp [gau, wave, qf, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat,
      b, c, dotProduct, ← Finset.mul_sum, mul_assoc]
  have pi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using Real.pi_pos
  have hc : (∑ i, c i ^ 2) / (4*b) = ↑(-π/2 * qf y) := by
    unfold qf b c
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, neg_sq, mul_pow, Complex.I_sq]
    field_simp; ring
  simp_rw [e]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb, hc,
    show ↑π / b = ((1/2:ℝ):ℂ) by unfold b; push_cast; field_simp,
    norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  rw [pow_two, ← Real.rpow_add (by positivity),
    ← Complex.add_re, add_halves, Complex.natCast_re, Real.rpow_natCast,
    pow_two, ← exp_add, gau]
  congr 2; ring

variable {G : Type*} [AddCommGroup G] [Countable G] {e : G →+ (ι → ℝ)} {v : ℝ}
variable (T : HR.Tiling e v)

def theta (e : G →+ (ι → ℝ)) := ∑' g, gau 1 (e g)

include T in
lemma bounded {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x, Summable (fun g ↦ gau a (x + e g)) ∧ (∑' g, gau a (x + e g)) ≤ C := by
  let B := π * a * (Fintype.card ι * T.rad^2)
  refine T.sample (fun x ↦ (gau_pos _ _).le) (fun x ↦ exp B * gau (a/2) x)
    ((int_gau (half_pos ha)).const_mul _) ?_
  intro x y hy
  have h : qf (y+x) ≤ 2 * (Fintype.card ι * T.rad^2 + qf x) := by
    rw [qf, qf, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    have hy' : |y i| ≤ T.rad := (norm_le_pi_norm y i).trans (T.norm_le_rad _ hy)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hy' 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (y i - x i)]
  rw [gau, gau, ← exp_add, exp_le_exp]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ π * a / 2 by positivity)
  dsimp [B]
  nlinarith only [h']

include T in
lemma summable_theta : Summable (fun g ↦ gau 1 (e g)) := by
  simpa using ((bounded T zero_lt_one).choose_spec 0).1

def P (e : G →+ (ι → ℝ)) (x : ι → ℝ) := ∑' g, gau 2 (x + e g)

lemma P_meas : Measurable (P e) := by
  unfold P gau qf; fun_prop

omit [Countable G] in
lemma P_period (x) (g) : P e (x + e g) = P e x := by
  unfold P
  simp_rw [add_assoc, ← map_add]
  exact (Equiv.addLeft g).tsum_eq (fun g ↦ gau 2 (x + e g))

include T

lemma P_bound : ∃ C, ∀ x, ‖P e x‖ ≤ C := by
  obtain ⟨C,h⟩ := bounded T (show 0 < 2 by norm_num)
  refine ⟨C, fun x ↦ ?_⟩
  rw [P, Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ (gau_pos _ _).le))]
  exact (h x).2

private lemma P_corr (z : ι → ℝ) :
    (∫ x in T.base, P e (x+z) * P e x) =
      (1/2 : ℝ)^Fintype.card ι * ∑' g, gau 1 (z + e g) := by
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e (x+z) * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul
      (P_meas.comp (measurable_id'.add_const z)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ hC _)
  calc
    _ = ∫ x, P e (x+z) * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [add_right_comm _ (e _) z, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + (z + e g)) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right, add_assoc]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact ((bounded T zero_lt_one).choose_spec z).1.mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]

lemma wave_P (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) :
    ‖∫ x in T.base, (P e x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  have hi : Integrable (fun x ↦ (gau 2 x : ℂ) * conj (wave y x)) :=
    (int_gau (by norm_num)).ofReal.mul_bdd (wave_cont y).star.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x ↦ by simp [wave_norm])
  rw [← wave_gau, ← T.integral_period hi]
  simp_rw [wave_shift, hy, mul_one, tsum_mul_right, P, Complex.ofReal_tsum]

lemma wave_zero (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (hne : y ≠ 0) :
    (∫ x in T.base, wave y x) = 0 := by
  obtain ⟨z,hz⟩ := wave_half hne
  have hi : IntegrableOn (wave y) T.base :=
    (integrableOn_const (C := (1:ℝ)) T.vol_lt_top.ne).mono'
      (wave_cont y).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ (wave_norm y x).le)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, hz, mul_neg_one, integral_neg] at h
  exact neg_eq_self.mp h

private lemma cross (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (z : ι → ℝ) :
    conj (∫ x in T.base, (P e x : ℂ) * conj (wave y x)) *
      (∫ x in T.base, (P e (x+z) : ℂ) * conj (wave y x)) =
      ↑((1/2 : ℝ)^Fintype.card ι) * (wave y z * gau 1 y) := by
  have hi : IntegrableOn (fun x ↦ (P e x : ℂ) * conj (wave y x)) T.base := by
    obtain ⟨C,hC⟩ := P_bound T
    exact (integrableOn_const (C := C) T.vol_lt_top.ne).mono'
      (P_meas.complex_ofReal.mul (wave_cont y).star.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [wave_norm] using hC x)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [P_period, wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, map_mul, ← mul_assoc, integral_mul_const] at h
  have hz : conj (wave y z) * wave y z = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, wave_norm]; simp
  rw [← mul_one (∫ x in T.base, (P e (x+z) : ℂ) * _), ← hz, ← mul_assoc _ (conj _), h,
    ← mul_assoc, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm, wave_P T y hy,
    Complex.ofReal_mul]
  ring

/-- The bound for a lattice and its dual, with the translated summation formula
when the bound is sharp. -/
theorem poisson_lattice {I : Type*} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n) :
    (∑' i, gau 1 (y i)) ≤ exp v * theta e ∧
    (HasSum (fun i ↦ gau 1 (y i)) (exp v * theta e) → ∀ z : ι → ℝ,
      HasSum (fun i ↦ wave (y i) z * gau 1 (y i))
        ((exp v : ℂ) * ↑(∑' g, gau 1 (z + e g)))) := by
  classical
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  let μ := volume.restrict T.base
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using T.vol_lt_top⟩
  have W (i) : MemLp (wave (y i)) 2 μ :=
    .of_bound (wave_cont _).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ (wave_norm ..).le)
  have ho (i j) : ⟪(W i).toLp _, (W j).toLp _⟫_ℂ = if i = j then (exp v : ℂ) else 0 := by
    rw [inner_two]
    simp_rw [wave_sub]
    split
    · subst j
      simp [μ, wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  obtain ⟨C,hC⟩ := P_bound T
  have hq (u) : MemLp (fun x ↦ (P e (x+u) : ℂ)) 2 μ :=
    .of_bound (P_meas.complex_ofReal.comp
      (measurable_id'.add_const u)).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ (Complex.norm_real _).trans_le (hC _))
  have hf : MemLp (fun x ↦ (P e x : ℂ)) 2 μ := by simpa using hq 0
  have energy : ‖hf.toLp _‖^2 = (1/2 : ℝ)^Fintype.card ι * theta e := by
    simp_rw [norm_two, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
    simpa only [μ, theta, add_zero, zero_add] using P_corr T 0
  obtain ⟨hle, heq⟩ := bessel (exp_pos v) ho (hf.toLp _)
  constructor
  · simp_rw [inner_two, μ, fun i ↦ wave_P T _ (hp i), tsum_mul_left] at hle
    rw [energy, mul_left_comm (exp v)] at hle
    exact le_of_mul_le_mul_left hle (by positivity)
  intro sat z
  have heq := heq (by
    rw [energy]
    simp_rw [inner_two, μ, fun i ↦ wave_P T _ (hp i)]
    rw [mul_left_comm (exp v)]
    exact sat.mul_left _) ((hq z).toLp _)
  simp_rw [inner_two, μ, fun i ↦ cross T _ (hp i) z, Complex.conj_ofReal,
    ← Complex.ofReal_mul, integral_complex_ofReal, P_corr T] at heq
  have hc : (↑((1/2 : ℝ)^Fintype.card ι) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_mul, mul_left_comm (exp v : ℂ)] at heq
  simpa only [inv_mul_cancel_left₀ hc] using heq.mul_left
    ((↑((1/2 : ℝ)^Fintype.card ι) : ℂ))⁻¹

end OAI.NumberTheory.RankCircuits.Zeta
