/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice

/-!
# Greatest optimizers under an optimal core action

Includes `Optimal` ⇒ `PScaling`. Instances inferring `Basic`, `Scaling`
have already been provided. All instances here are `Prop`-valued.

Dot notation on the code endpoint(s):
* `code_PHi_Icc`, `tr_PHi_Icc`.
* `code_PHi_le`.

On the whole, `Neutral.code_PHi`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} {G : QGroup} {A : W.C.Ob} {a b : W.G.Cut}
  {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

namespace CoreAction.Code
variable {Φ : CoreAction W G} [Φ.Optimal]

section
variable (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
  (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include ha hb hab hp hc

lemma code_PHi_Icc (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) := by
  simpa using (Optimal.upper ha hb hab (hp.reindex (Fintype.equivFin ι).symm)
    (fun _ => hc _) t)

end

section
variable (hb : Φ.Code A b) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include hb hp hc

lemma code_PHi_le (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ≤ b)).PHi p t) := by
  simpa using (hb.neutral.code_bot Φ).code_PHi_Icc hb bot_le hp hc t

end
end CoreAction.Code

namespace Coh.Neutral
variable (Φ : CoreAction W G) [Φ.Optimal] (h : W.Neutral A)
  (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include h hp hc

lemma code_PHi (t : ℝ) : Φ.Code A ((W.D A).PHi p t) := by
  simpa only [Coh.restrict_le_full] using (h.code_full Φ).code_PHi_le hp hc t

end Coh.Neutral

variable [W.Metric]

namespace CoreAction

private lemma P_le_tr (Φ : CoreAction W G) [Φ.Optimal] (h : W.Neutral A)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (z : Z G) (t : ℝ) :
    z.R * (W.D A).P p t ≤ (W.D A).P (Φ.trPens A p z) (z.R * t) := by
  have hx := h.code_PHi Φ hp hc t
  rw [← (h.bundle.good.closedLaw.PHi_opt hp t).eq,
    ← hx.pObj_tr (fun i => (hc i).core)]
  exact h.bundle.good.pObj_le_P _ _ (hx.tr z).reg

instance (priority := low) (Φ : CoreAction W G) [Φ.Optimal] : Φ.PScaling where
  P_tr h _ _ hp hc z t := by
    refine le_antisymm ?_ (P_le_tr Φ h hp hc z t)
    have e := P_le_tr Φ h (hp.tr Φ _ z) (fun i => (hc i).tr z) z⁻¹ (z.R * t)
    rw [Z.R_inv,inv_mul_cancel_left₀ z.R_pos.ne',
      Φ.trPens_trPens_inv (fun i => (hc i).core)] at e
    exact (inv_mul_le_iff₀ z.R_pos).mp e

namespace Code

section
variable {Φ : CoreAction W G} [Φ.Basic] [Φ.Scaling]
  {x y : W.G.Cut} (hx : Φ.Code A x) (hy : Φ.Code A y)
  {P Q : W.G.Cut → Prop} {z : Z G}
include hx hy
omit [W.Metric]

/-- Criterion for matching greatest optima. -/
lemma tr_greatest (xp : P x) (yq : Q y) (gx : ∀ v, P v → v ≤ x) (gy : ∀ v, Q v → v ≤ y)
    (tr : ∀ v, Φ.Code A v → (Q (Φ.tr A v z) ↔ P v)) :
    Φ.tr A x z = y := by
  apply le_antisymm (gy _ ((tr _ hx).mpr xp))
  have t := hy.tr z⁻¹
  have q : Q (Φ.tr A (Φ.tr A y z⁻¹) z) := (hy.core.tr_inv_tr z).symm ▸ yq
  have l := (t.core.tr_le_tr hx.core z).mpr (gx _ ((tr _ t).mp q))
  rwa [hy.core.tr_inv_tr] at l

end

variable {Φ : CoreAction W G} [Φ.Optimal]
section
variable (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
  (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include ha hb hab hp hc

lemma tr_PHi_Icc (z : Z G) (t : ℝ) :
    Φ.tr A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) z =
      ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).PHi
        (Φ.trPens A p z) (z.R * t) := by
  have l := (ha.core.tr_le_tr hb.core z).mpr hab
  have hz := hp.tr Φ A z
  have d := ha.bundle.good.closedLaw
  have d₁ := d.restrict_Icc ⟨_, ha.reg, le_rfl, hab⟩
  have d₂ := d.restrict_Icc ⟨_, (ha.tr z).reg, le_rfl, l⟩
  exact tr_greatest (ha.code_PHi_Icc hb hab hp hc t)
    ((ha.tr z).code_PHi_Icc (hb.tr z) l hz (fun i => (hc i).tr z) _)
    (d₁.PHi_opt hp t) (d₂.PHi_opt hz _)
    (fun _ => d₁.le_PHi hp) (fun _ => d₂.le_PHi hz)
    (fun _ hv => ha.popt_tr_Icc hb hab hp hc hv z t)

end

end Code
end CoreAction

end OAI.NumberTheory.BSD.RADCOM
