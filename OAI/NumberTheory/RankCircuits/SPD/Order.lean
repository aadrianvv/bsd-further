/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)

variable (p q : SPD n)
section
omit [DecidableEq n]

instance : PartialOrder (SPD n) where
  le p q := ∀ x, p.eval x ≤ q.eval x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := le_trans (h x) (k x)
  le_antisymm _ _ h k := ext_eval fun x => le_antisymm (h x) (k x)

theorem le_iff_eval : p ≤ q ↔ ∀ x, p.eval x ≤ q.eval x := Iff.rfl

end

theorem pull_mono (g : GL n ℝ) {p q : SPD n} (h : p ≤ q) : p.pull g ≤ q.pull g := by
  intro x
  rw [eval_pull, eval_pull]; exact h _

theorem pull_le_pull_iff (g : GL n ℝ) : p.pull g ≤ q.pull g ↔ p ≤ q :=
  ⟨fun h => by simpa using pull_mono g⁻¹ h, pull_mono g⟩

theorem diagE_le_diagE_iff (u v : n → ℝ) : diagE u ≤ diagE v ↔ u ≤ v := by
  constructor
  · intro h i
    simpa [mat_diagE] using h (Pi.single i 1)
  · intro h x
    rw [eval_diagE, eval_diagE]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h i)) (sq_nonneg _)

theorem flat_le_flat_iff (g : GL n ℝ) (u v : n → ℝ) :
    flat g u ≤ flat g v ↔ u ≤ v := by
  rw [flat, flat, pull_le_pull_iff, diagE_le_diagE_iff]

theorem inv_le_inv_iff : p⁻¹ ≤ q⁻¹ ↔ q ≤ p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [inv_flat, inv_flat, flat_le_flat_iff, flat_le_flat_iff, neg_le_neg_iff]

theorem chord_mono {p q : SPD n} (h : p ≤ q) : Monotone (p.chord q) := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [flat_le_flat_iff] at h
  intro s t st
  simpa only [chord_flat, flat_le_flat_iff, smul_zero, zero_add] using
    (show s • b ≤ t • b from fun i => mul_le_mul_of_nonneg_right st (h i))

omit [DecidableEq n] in
theorem eval_add_le (x y : n → ℝ) {a : ℝ} (ha : 0 < a) :
    p.eval (x+y) ≤ (1+a) * p.eval x + (1+a⁻¹) * p.eval y := by
  have h := p.eval_nonneg (-a • x + y)
  rw [eval_add, eval_smul, smul_dotProduct, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ha
  rw [eval_add, mul_add a ((1+a)*_), ← mul_assoc a (1+a⁻¹), mul_add a 1, mul_inv_cancel₀ ha.ne']
  linear_combination h

end OAI.NumberTheory.RankCircuits.SPD
