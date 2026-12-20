/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.LEX.Coin

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α β A B : Type} {ι : Type} [Fintype ι]
variable {a : Chart S ι} {k : Sector ι} {x : Station C α} {y : Station C β}

lemma Hue.lower (f : α → β) {g : β → A} (h : Hue a x k (g ∘ f))
    (j : ∀ T : Config S K β, T.Good →
      y.reel.price .cold T ≤ x.reel.price .cold (pull f T)) :
    Hue a y k g := by
  intro p hp
  apply le_antisymm _ (solo_nonneg ..)
  refine (j _ good_record).trans ?_
  rw [pull_record]
  exact (h p hp).le

lemma Typed.tint {E : Studio ι} {f : E.Ω → α} {g : α → A}
    {c : E.lex.Chart} {d : Station E.C α}
    (h : Typed k (g ∘ f)) (j : c.Colors f d) :
    Hue E.a d k g :=
  Hue.lower (f ∘ c.emb) (h.every (j.uses.map g)) fun _ => j.cold

open Reel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {u : Reel C Ω α} {v : Reel C Ω β} {f : α → β}

open Kit

-- Refines Traffic.block in OAI.NumberTheory.RankCircuits.DeskTheory.Grading.

end OAI.NumberTheory.EllipticRank.ANG
