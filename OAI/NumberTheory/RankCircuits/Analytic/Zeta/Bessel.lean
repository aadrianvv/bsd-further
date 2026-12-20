/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-! Bessel’s inequality and its equality case from the same projection identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

lemma bessel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq I] {V : ℝ} (hV : 0 < V) {w : I → E}
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) (p : E) :
    (∑' i, ‖⟪w i, p⟫_ℂ‖^2) ≤ V * ‖p‖^2 ∧
    (HasSum (fun i ↦ ‖⟪w i, p⟫_ℂ‖^2) (V * ‖p‖^2) → ∀ q : E,
      HasSum (fun i ↦ conj (⟪w i, p⟫_ℂ) * ⟪w i, q⟫_ℂ) (V * ⟪p, q⟫_ℂ)) := by
  let S (s : Finset I) := ∑ i ∈ s, ⟪w i, p⟫_ℂ • w i
  let u := (V:ℂ) • p
  have hz (s) (i) (hi : i ∈ s) : ⟪w i, u - S s⟫_ℂ = 0 := by
    unfold u
    rw [inner_sub_right, inner_smul_right]
    simp [S, inner_smul_right, inner_sum, hw, hi, mul_comm]
  have key (s) : dist (S s) u ^ 2 =
      V * (V * ‖p‖^2 - ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) := by
    have H : ⟪S s, u - S s⟫_ℂ = 0 := by
      unfold S
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [inner_smul_left, hz s i hi, mul_zero]
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_inj]
    push_cast
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - S s)).symm.trans ?_
    rw [inner_sub_left, H, sub_zero]
    unfold u
    rw [inner_smul_left]
    simp only [S, inner_sub_right, inner_smul_right, inner_sum,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp_rw [← inner_conj_symm p (w _), Complex.mul_conj, ← Complex.sq_norm]
    push_cast; rfl
  constructor
  · refine Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) (fun s ↦ sub_nonneg.mp ?_)
    exact nonneg_of_mul_nonneg_right ((key s) ▸ sq_nonneg (dist (S s) u)) hV
  intro sat q
  have ht : Tendsto S atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    change Tendsto (fun s ↦ ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) atTop (𝓝 (V * ‖p‖^2)) at sat
    have hh : Tendsto (fun s ↦ dist (S s) u ^ 2) atTop
        (𝓝 (V * (V * ‖p‖^2 - V * ‖p‖^2))) := by
      simp_rw [key]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub sat)
    simpa [Real.sqrt_sq dist_nonneg] using hh.sqrt
  change Tendsto _ atTop _
  simpa only [S, sum_inner, inner_smul_left, u, Complex.conj_ofReal] using
    ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := q))

lemma inner_two {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp _, hg.toLp _⟫_ℂ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply]

lemma norm_two {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp _‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)).symm.trans ?_
  rw [inner_two,
    ← integral_complex_ofReal]
  simp_rw [Complex.mul_conj, Complex.sq_norm]

end OAI.NumberTheory.RankCircuits.Zeta
