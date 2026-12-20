/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Slope
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Pressures under relaxation

Pressures at passing finite families of penalties converge, and
optimizers pass to recovering representatives of optimizers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {ι κ κ' : Type*} {L : ι → Type*} {M : Type*}
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop}
variable {ps : ∀ i, Pens κ (L i)} {p : Pens κ M}
variable {qs : ∀ i, Pens κ' (L i)} {q : Pens κ' M}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

namespace Pens

/-- A passing family of penalties. -/
structure Pass (l : Filter ι) (R : (∀ i, L i) → M → Prop)
    (ps : ∀ i, Pens κ (L i)) (p : Pens κ M) : Prop where
  w (k) : Tendsto (fun i => (ps i).w k) l (𝓝 (p.w k))
  tgt (k) : R (fun i => (ps i).tgt k) (p.tgt k)

namespace Pass

theorem single (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => .single (ts i) (xs i)) (.single t x) :=
  ⟨fun _ => ht, fun _ => hx⟩

variable (hp : Pass l R ps p)
include hp

theorem append (hq : Pass l R qs q) :
    Pass l R (fun i => (ps i).append (qs i)) (p.append q) where
  w
    | .inl k => hp.w k
    | .inr k => hq.w k
  tgt
    | .inl k => hp.tgt k
    | .inr k => hq.tgt k

theorem push (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => (ps i).push (ts i) (xs i)) (p.push t x) :=
  hp.append (.single ht hx)

end Pass
end Pens

variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable [Fintype κ]

namespace Pens.Pass

variable (hp : Pens.Pass l R ps p)
include hp

theorem loss (h : ValCone l us u R) (hx : R xs x) :
    Tendsto (fun i => (ps i).loss (xs i)) l (𝓝 (p.loss x)) :=
  tendsto_finsetSum _ fun k _ =>
    (hp.w k).mul ((h.tendsto_len_one hx).sub (h.tendsto_len_one (h.inf hx (hp.tgt k))))

theorem loss_bdd (h : ValCone l us u R) :
    ∃ c : ℝ, ∀ᶠ i in l, ∀ x, x ≤ us i → |(ps i).loss x| ≤ c := by
  let b i := (∑ k, |(ps i).w k|) * (len (us i) - len (⊥ : L i))
  have hb : Tendsto b l (𝓝 ((∑ k, |p.w k|) * (len u - len (⊥ : M)))) :=
    (tendsto_finsetSum _ fun k _ => (hp.w k).abs).mul
      ((h.tendsto_len_one h.top).sub (h.tendsto_len_one h.bot))
  obtain ⟨c, hc⟩ := hb.isBoundedUnder_le
  change ∀ᶠ i in l, b i ≤ c at hc
  refine ⟨c, hc.mono fun i hi x hx => le_trans ?_ hi⟩
  exact (ps i).abs_loss_le x fun _ => sub_le_sub (len_mono hx) (len_mono bot_le)

end Pens.Pass

namespace Deg

namespace Relaxed

variable (h : Relaxed U us u R d D)
include h

theorem penalize (hp : Pens.Pass U R ps p) :
    Relaxed U us u R (fun i => (d i).penalize (ps i)) (D.penalize p) := by
  refine h.plus (f := fun i y => -(ps i).loss y) (F := fun y => -p.loss y)
    ?_ (fun hx => (hp.loss h.cone hx).neg)
  obtain ⟨c, hc⟩ := hp.loss_bdd h.cone
  refine ⟨c, ?_⟩
  filter_upwards [hc, h.host] with i hc hi
  exact fun x hx => (neg_le_abs _).trans (hc x (hi hx))

variable [∀ i, LenZero (L i)] [LenZero M]

/-- Pressures converge. -/
theorem tendsto_P (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).P (ps i) (ts i)) U (𝓝 (D.P p t)) :=
  (h.penalize hp).tendsto_H ht.neg

theorem tendsto_pinCost {ss : ι → ℝ} {s : ℝ}
    (hx : R xs x) (ht : Tendsto ts U (𝓝 t)) (hs : Tendsto ss U (𝓝 s)) :
    Tendsto (fun i => (d i).pinCost (xs i) (ts i) (ss i)) U (𝓝 (D.pinCost x t s)) :=
  (ht.mul (h.cone.tendsto_len_one hx)).sub
    (h.tendsto_P (.single (ht.add hs) hx) ht)

end Relaxed

end Deg
end OAI.NumberTheory.BSD.RADCOM
