/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Place.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- The absolute value on `Cp p`. Sharing this term between tariffs lets
the kernel compare them without unfolding the norm on the completion. -/
def cpAbsoluteValue (p : Nat.Primes) : AbsoluteValue (Cp p) ℝ :=
  NormedField.toAbsoluteValue _

end OAI.NumberTheory.RankCircuits
