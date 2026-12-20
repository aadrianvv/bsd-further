/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Topology.Algebra.Group.Order
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import Mathlib.Analysis.Calculus.Deriv.Comp

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology DistRank

variable {L ι : Type*} [Fintype ι] {D : Deg L ℝ}

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma Weak.sortable (h : D.Weak) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Weak.relativeLaw (h : D.Weak) : D.RelativeLaw :=
  ⟨h.sortable, h.usc⟩

end

variable [ValLat L] {p : Pens ι L} {x y : L} {s t : ℝ}

lemma POpt.toOpt (hx : D.POpt p t x) : (D.penalize p).Opt (-t) x :=
  (popt_iff_opt ..).mp hx

lemma POpt.reg (hx : D.POpt p t x) : D.Reg x := hx.1

lemma POpt.eq (hx : D.POpt p t x) : D.pObj p t x = D.P p t := hx.2

lemma Sortable.penalize (h : D.Sortable) (hp : p.Nonneg) :
    (D.penalize p).Sortable :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

section
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma ClosedLaw.penalize (h : D.ClosedLaw) (hp : p.Nonneg) :
    (D.penalize p).ClosedLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (by fun_prop) ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

lemma RelativeLaw.penalize (h : D.RelativeLaw) (hp : p.Nonneg) :
    (D.penalize p).RelativeLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (by fun_prop) ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

end

variable [OrderBot L] [LenZero L]

lemma Feasible.pObj_le_of_popt (h : D.Feasible) (hx : D.POpt p t x) (hy : D.Reg y) :
    D.pObj p t y ≤ D.pObj p t x :=
  (h.popt_iff.mp hx).2 _ hy

lemma Feasible.tangent_pObj (h : D.Feasible) (hx : D.Reg x) (p : Pens ι L) (s t : ℝ) :
    D.pObj p s x + (t-s) * len x ≤ D.P p t := by
  apply le_trans _ (h.pObj_le_P p t hx)
  exact le_of_eq (by unfold pObj; ring)

lemma Feasible.tangent_popt (h : D.Feasible) (hx : D.POpt p s x) (t : ℝ) :
    D.P p s + (t-s) * len x ≤ D.P p t :=
  hx.eq ▸ h.tangent_pObj hx.reg p s t

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

lemma d1_le_P (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.P p (t+a) + D.P p (t-a) - (D.pObj p t x + D.pObj p t y) := by
  rw [add_comm (D.P ..), P, P, pObj_eq_score, pObj_eq_score,
    show -(t-a) = -t+a by ring, show -(t+a) = -t-a by ring]
  exact (h.penalize hp).d1_le hx hy (-t) a

lemma popt_unique [Strict L] (hd : DifferentiableAt ℝ (D.P p) t)
    (hx : D.POpt p t x) (hy : D.POpt p t y) : x = y :=
  (h.penalize hp).opt_unique (differentiableAt_comp_neg.mp hd) hx.toOpt hy.toOpt

end Sortable

variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {ι' : Type*} {l : Filter ι'} {z : ι' → ℝ} {w : ι' → L}

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

lemma PHi_opt (t : ℝ) : D.POpt p t (D.PHi p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).hi_opt _)

lemma PHi_reg (t : ℝ) : D.Reg (D.PHi p t) :=
  (h.PHi_opt hp t).reg

lemma le_PHi (hx : D.POpt p t x) : x ≤ D.PHi p t :=
  (h.penalize hp).le_hi hx.toOpt

lemma monotone_PHi : Monotone (D.PHi p) :=
  fun _ _ le => (h.penalize hp).antitone_hi (neg_le_neg le)

lemma popt_right (tz : Tendsto z l (𝓝[>] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PHi p t)) :=
  (h.penalize hp).opt_left (tendsto_neg_nhdsGT.comp tz) (hw.mono fun _ hi => hi.toOpt)

lemma PLo_opt (t : ℝ) : D.POpt p t (D.PLo p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).lo_opt _)

lemma PLo_reg (t : ℝ) : D.Reg (D.PLo p t) :=
  (h.PLo_opt hp t).reg

lemma PLo_le (hx : D.POpt p t x) : D.PLo p t ≤ x :=
  (h.penalize hp).lo_le hx.toOpt

lemma popt_left (tz : Tendsto z l (𝓝[<] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PLo p t)) :=
  (h.penalize hp).opt_right (tendsto_neg_nhdsLT.comp tz) (hw.mono fun _ lo => lo.toOpt)

/-- Closure argument for proving a property of both extremal optimizers. -/
lemma popt_mem (c : Set L) (hc : IsClosed c)
    (hd : ∀ t, DifferentiableAt ℝ (D.P p) t → D.PHi p t ∈ c)
    (t : ℝ) : D.PHi p t ∈ c ∧ D.PLo p t ∈ c := by
  have d := dense_diff (h.convexOn_P p)
  constructor
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_right hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show t < u from hu)
    exact hu' hx (hd x dx)
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_left hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show u < t from hu)
    exact hu' hx (hd x dx)

end ClosedLaw
end OAI.NumberTheory.BSD.RADCOM.Deg
