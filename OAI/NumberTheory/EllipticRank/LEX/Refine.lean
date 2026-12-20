/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.LEX.Cast

/-! Passing a coin through an extension. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Config
variable {α β : Type}

/-- Signal rate inside a station. -/
def value (E : Env) (x : Station E.C α) (g : α → β) :=
  x.reel.H g * (E.D / E.Z)

attribute [local instance] Kit.flow_laws

lemma value_pair (E : Env) (x : Station E.C α) {γ : Type} (g : α → β) (k : α → γ)
    (j : Function.Injective (fun a => (g a,k a))) :
    E.rate x ≤ E.value x g + E.value x k := by
  rw [rate,value,value,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg E.D_pos.le E.Z_pos.le)
  let b := E.kit.box x
  have t : b.H (fun a => (g a,k a)) ≤ b.H g + b.H k := b.ctx.ent_pair_le ..
  rw [b.H_inj j,Kit.e_eq,Kit.H_eq,Kit.H_eq] at t
  exact t

variable {c : E.Chart} {x : Station E.C α} {f : E.Ω → α} {g : α → β}
variable {y : Reel E.C x.Ω β}

lemma scripted_price (ry : y.Ready) (s : x.reel.Scripted y g)
    {T : Config E.S E.K β} (t : T.Good) :
    y.price .cold T ≤ x.reel.price .cold (pull g T) := by
  obtain ⟨a,h⟩ := s.zero
  have p := h.price s.port x.ready.roll ry.roll .cold t
  simp only [shift_zero,sub_zero] at p
  rwa [add_comm,x.ready.roll.collapse x.ready.ported ((good_pull _).mpr t)] at p

lemma Chart.Colors.post (h : c.Colors f x) (ry : y.Ready) (s : x.reel.Scripted y g) :
    c.Colors (g ∘ f) ry.box where
  uses := h.uses.map _
  cold t := by
    have p := (scripted_price ry s t).trans (h.cold ((good_pull _).mpr t))
    rw [pull_pull] at p
    exact p

namespace Trace
variable {τ : E.Trace} {X : Exact E.Ω}

lemma Coin.value_le (h : τ.Coin X f x) (g : α → β) :
    E.value x g ≤ τ.H X (g ∘ f) := h.H_le g

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
