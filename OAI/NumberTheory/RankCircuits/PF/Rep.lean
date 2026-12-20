/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
public import OAI.NumberTheory.RankCircuits.QPrice.Operations
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

/-- Single state with price, at inverse temperature `k/t`. -/
structure State (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  t : ℕ
  pos : 0 < t
  price : QPrice S.Site v na (k / t)

/-- Convergence to the prescribed geometry. -/
structure Good {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (f : Filter (State S v na k)) : Prop where
  temp : Tendsto State.t f atTop
  step {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Tendsto (fun i => i.price.dist x y) f (𝓝 d)
  core (h : na = true) (R : ℝ) :
    ∀ᶠ i in f, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      i.price.dist (S.core x) (S.core y) = dist x y
  core_fast (x y : ℝ) :
    Tendsto (fun i => (i.price.dist (S.core x) (S.core y) - dist x y) * Real.log i.t) f (𝓝 0)

/-- Ultralimit price, indexed over all states (so all such
representatives themselves form a fixed type). -/
structure Rep (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  u : Ultrafilter (State S v na k)
  good : Good u.toFilter

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

/-- Convenient filter dot-notation. -/
abbrev Rep.f (P : Rep S v na k) := P.u.toFilter

variable {K : Type} [Field K]

/-- On which coefficients/temperatures we test. -/
inductive Mode : {L : Type} → [Field L] →
    (K →+* L) → AbsoluteValue L ℝ → Bool → ℝ → Prop where
| cold (σ : Arch K) : Mode σ (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
| arch (σ : Arch K) (k : ℝ) (hk : 0 < k) : Mode σ (NormedField.toAbsoluteValue ℂ) false k
| fin {p : Nat.Primes} (σ : FinEmb K p) (k : ℝ) (hk : 0 < k) :
    Mode σ (NormedField.toAbsoluteValue (Cp p)) true k

end OAI.NumberTheory.RankCircuits.PF
