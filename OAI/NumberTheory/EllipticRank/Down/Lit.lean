/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.InternalLaw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u

/-- Use with `standardize` to establish Plot on an internally-defined family. -/
lemma lit {J : Probe} {A : J → Obj.{u}} {x : ∀ i, A i}
    (h : ∃ t : J ⟶ᵢ Dyn.{u}, ∀ i, ibox (x i) = t i) :
    Plot x := by
  obtain ⟨t,h⟩ := h
  exact ⟨t,funext h⟩

end OAI.NumberTheory.RankCircuits.NSA
