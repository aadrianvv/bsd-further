/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.HMap
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Strong maps preserve optimizers

Including after arbitrary finite tilts in penalty form.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Strict] [V.Strict]
variable {A : W.C.Ob} {X : W.G.Cut} {t : ℝ}
variable {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

namespace Map

variable (F : W.Map V)

theorem loss_cut {B : W.G.Ob} (hle : ∀ i, p.tgt i ≤ B.full) (hx : X ≤ B.full) :
    (p.map F.g.cut).loss (F.g.cut X) = p.loss X := by
  unfold Pens.loss
  apply Finset.sum_congr rfl
  intro i _
  change p.w i * (len _ - len (_ ⊓ F.g.cut (p.tgt i))) = _
  rw [F.len_cut hx, ← F.g.cut_infT hx (hle i), F.len_cut (inf_le_left.trans hx)]

end Map

namespace Strong

variable (F : W.Strong V)

theorem hmap_penalize (ha : W.Bundle A) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D A).penalize p).HMap ((V.D (F.c.ob A)).penalize (p.map F.g.cut)) F.g.cut where
  reg := F.reg
  deg hx := congrArg₂ (· - ·) (F.deg hx) (F.loss_cut hle (show W.Reg A _ from hx).le)
  length hx := F.len_cut (show W.Reg A _ from hx).le
  H := by
    funext s
    simpa only [Deg.P, neg_neg] using F.P ha hp hle (-s)

theorem popt (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full)
    (hx : (W.D A).POpt p t X) :
    (V.D (F.c.ob A)).POpt (p.map F.g.cut) t (F.g.cut X) := by
  have ha := (show W.Reg A X from hx.1).bundle
  rw [Deg.popt_iff_opt] at hx ⊢
  exact (F.hmap_penalize ha hp hle).opt hx

variable [W.Metric] [V.Metric]

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
