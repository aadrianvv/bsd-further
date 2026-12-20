/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits


namespace Flow.Ctx.Dom

variable {F : Flow} {A B : Type} {c d e : Ctx F}
  {f : c.Ω → A} {g : d.Ω → A} {h : e.Ω → A}

lemma refl (c : Ctx F) (f : c.Ω → A) : c.Dom f c f :=
  ⟨subset_rfl, fun _ _ _ => le_rfl⟩

lemma trans (h₁ : c.Dom f d g) (h₂ : d.Dom g e h) : c.Dom f e h :=
  ⟨h₁.1.trans h₂.1, fun z _ a => (h₁.2 z a).trans (h₂.2 z a)⟩

lemma comp (h : c.Dom f d g) (a : A → B) :
    c.Dom (a ∘ f) d (a ∘ g) := by
  refine ⟨?_, fun z _ b => h.2 z (b ∘ a)⟩
  simpa only [Set.range_comp] using Set.image_mono (f := a) h.1

lemma le_ent [Laws F] (h : c.Dom f d g) : c.ent f ≤ d.ent g := by
  rw [← c.ent_prod_fst c, ← d.ent_prod_fst c]
  exact h.2 c (fun x _ => x)

end Flow.Ctx.Dom

namespace DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β γ A B : Type}

lemma wt_pos (K : Type) [Field K] [NumberField K] : 0 < wt K := by
  rw [wt]
  exact inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)

namespace Desk

section
variable [Flow.Laws P.flow] (x : Desk P α)

lemma ht_nonneg : 0 ≤ x.ht := Flow.Laws.ht_nonneg x.bundle

lemma H_nonneg (f : α → A) : 0 ≤ x.H f := x.ctx.ent_nonneg f

lemma e_nonneg : 0 ≤ x.e := x.H_nonneg id

lemma H_le_e (f : α → A) : x.H f ≤ x.e := x.ctx.ent_comp_le f id

lemma H_inj {f : α → A} (h : Function.Injective f) : x.H f = x.e :=
  x.ctx.ent_comp_eq h id

lemma H_le (f : α → A) : x.H f ≤ Config.rangeLog f := Flow.Laws.size x.ctx f

end

section
variable [Grading P] (x : Desk P α)

lemma liquid_mono : Monotone x.liquid :=
  fun _ _ h => Grading.liquid x (fun w => (h w).trans Test.fst_le)

lemma ht_le (t : Ticket K α) : x.ht ≤ x.liquid t :=
  x.liquid_mono (show 0 ≤ t from fun _ => Test.nonneg)

end

variable {x : Desk P α} {y : Desk P β} {z : Desk P γ}
         {f : α → A} {g : β → A} {h : γ → A} {F : Frame S} {n : F.M}

lemma Carries.refl (x : Desk P α) (f : α → A) : x.Carries f x f :=
  fun _ => .refl _ _

lemma Carries.trans (h₁ : x.Carries f y g) (h₂ : y.Carries g z h) : x.Carries f z h :=
  fun _ => (h₁ _).trans (h₂ _)

lemma Carries.comp (h : x.Carries f y g) (a : A → B) : x.Carries (a ∘ f) y (a ∘ g) :=
  fun _ => (h _).comp a

lemma Vanish.carry (h : x.Vanish f) (hc : x.Carries f y g) : y.Vanish g :=
  fun v F U i j a => (hc v).zero F U i j.hBd a (h v F U i j a)

lemma Wall.carry (h : x.Wall F n f) (hc : x.Carries f y g) : y.Wall F n g :=
  fun v U i j k a => (hc v).zero F U i j a (h v U i j k a)

lemma Vanish.comp (h : x.Vanish f) (a : A → B) : x.Vanish (a ∘ f) :=
  fun v F U i j b => h v F U i j (b ∘ a)
lemma Wall.comp (h : x.Wall F n f) (a : A → B) : x.Wall F n (a ∘ f) :=
  fun v U i j k b => h v U i j k (b ∘ a)

lemma forward (x : Desk P α) [Probing P] (v) : (x.world v).Forward :=
  (Probing.single x v).forward

end Desk

namespace Merge

variable {c : Ctx P.flow} {x : Desk P c.Ω}

lemma ht (h : Merge c x) : x.ht ≤ c.height := by
  simpa only [Pi.zero_apply, Test.zero_pull, Finset.sum_const_zero]
    using! h.liquid (fun _ => 0)

lemma joint_H (h : Merge c x) (z : Ctx P.flow) (f : c.Ω × z.Ω → A) :
    (x.ctx.prod z).ent f = (c.prod z).ent f := by
  rw [Ctx.ent, Ctx.ent, x.ctx.zero_prod, c.zero_prod]
  exact h.joint z none 0 _ _

lemma dom (h : Merge c x) (f : c.Ω → A) : x.ctx.Dom f c f :=
  ⟨subset_rfl, fun z _ _ => (h.joint_H z _).le⟩

end Merge

namespace Kernel

variable [Grading P] {x k : Desk P α} {f : α → A} {r : ℝ}

lemma liquid (h : Kernel x f k r) (t : Ticket K α) (a : Request P.flow) :
    k.liquid t + r + a.rebate x.ctx f ≤ x.liquid t := by
  have L := h.budget t (fun _ => 0) (fun _ => le_rfl) a
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at L
  refine L.trans (Grading.liquid x (fun w => add_le_add le_rfl ?_))
  exact Test.exact_le.mpr (fun _ _ H => congrArg f (show id _ = _ from H.eq le_rfl))

lemma ht (h : Kernel x f k r) (a : Request P.flow) :
    k.ht + r + a.rebate x.ctx f ≤ x.ht := h.liquid 0 a

lemma liquid' (h : Kernel x f k r) (t : Ticket K α) :
    k.liquid t + r ≤ x.liquid t := by
  simpa [Request.rebate] using h.liquid t ⟨∅,0, by simp⟩

lemma ht' (h : Kernel x f k r) : k.ht + r ≤ x.ht := h.liquid' 0

end Kernel

end DeskTheory
end OAI.NumberTheory.RankCircuits
