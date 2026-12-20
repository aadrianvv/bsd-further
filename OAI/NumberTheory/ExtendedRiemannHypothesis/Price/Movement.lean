/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.QPrice.Movement
import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits
open Layout (atom)

variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

variable [DecidableEq S]

/-- A unit price has the original width on each pair of sites. -/
private lemma unit_dist (a b : S) : (QPrice.ofUnitPrice p).dist a b = W {a,b} := by
  rw [QPrice.dist_eq]
  exact QPrice.ofPrice_width (v := v) p zero_le_one (by simp) (by simp)

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  rw [← unit_dist p a b]
  exact (QPrice.ofUnitPrice p).move_leg_left L T a b

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  rw [← unit_dist p a b]
  exact (QPrice.ofUnitPrice p).move_leg L T a b

lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  apply (QPrice.ofUnitPrice p).move_le L T f g
  simpa only [unit_dist] using hd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
