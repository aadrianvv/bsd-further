/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Constants for second-prime comparison

Thicknesses and widths as fractions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare

/-- Surrogate cone depth threshold, relative to low width. -/
def τ : ℝ := 1 / 10^100

/-- Depth fraction on vertical packets in grids. -/
def δ : ℝ := τ^2 / 10

/-- Depth fraction in surrogate. -/
def σ : ℝ := τ - τ^2

/-- Depth fraction per placement in a pack of twenty. -/
def pack : ℝ := (1 - σ) / 20

lemma τ_pos : 0 < τ := by unfold τ; positivity
lemma δ_pos : 0 < δ := by unfold δ τ; positivity
lemma δ_lt_σ : δ < σ := by norm_num [σ, δ, τ]
lemma σ_pos : 0 < σ := δ_pos.trans δ_lt_σ
lemma τ_lt_pack : τ < pack := by norm_num [pack, σ, τ]
lemma pack_pos : 0 < pack := τ_pos.trans τ_lt_pack
lemma pack_small : pack < 1 / 20 := by norm_num [pack, σ, τ]
lemma pack_eq : 20 * pack + σ = 1 := by norm_num [pack, σ, τ]

/-- Error tolerance after surrogate replacement. -/
def tol : ℝ := 1 / 10^90

end OAI.NumberTheory.BSD.RADCOM.Compare
