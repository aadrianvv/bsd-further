/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail

/-! Tails and canonical splits. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set OAI.NumberTheory.HeckeWeil.AR
open scoped Segment DistRank

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {a b x u : L} {s t : ℝ}

namespace Segment

open Filter

omit [OrderBot L] [LenZero L] in
lemma complete_icc (a b : L) : IsComplete (Icc a b) := by
  intro f hf le
  obtain ⟨x,_,hx⟩ := IicComplete.complete b f hf (le.trans (principal_mono.mpr Icc_subset_Iic_self))
  have := hf.1
  exact ⟨x, isClosed_Icc.mem_of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp le), hx⟩

omit [OrderBot L] [LenZero L] in
lemma iicComplete_icc (a b : L) : IicComplete (Icc a b) :=
  have := (complete_icc a b).completeSpace_coe
  ⟨fun _ => isClosed_Iic.isComplete⟩

variable (h : D.Segment a b)
include h

lemma hi_interval [Nonempty (Icc a b)] (t) :
    ((D.interval a b).hi t : L) = (D.onSeg a b).hi t := by
  have := h.fact
  have := iicComplete_icc a b
  refine (h.closedLaw.le_hi ((h.opt_interval _).mp (h.full.hi_opt t))).antisymm ?_
  have o := h.closedLaw.hi_opt t
  exact h.full.le_hi ((h.opt_interval ⟨_,o.1.2⟩).mpr o)

lemma Ici (t) : (D.seg a b).μ.real (Ici t) = len ((D.onSeg a b).hi t) - len a := by
  have := h.fact
  have := iicComplete_icc a b
  rw [seg, h.full.Ici, len_icc, h.hi_interval]

end Segment

lemma _root_.OAI.NumberTheory.BSD.RADCOM.SLaw.unique_split {a b c d : SLaw} (e : a + b = c + d)
    (al : a.Lower t) (bu : b.Upper t) (cl : c.Lower t) (du : d.Upper t)
    (m : a.mass = c.mass) : a = c ∧ b = d := by
  have f (s) (ge : t ≤ s) : a.call s = c.call s := by
    simpa [(bu.mono ge).call, (du.mono ge).call] using congrArg (·.call s) e
  have p : a.moment = c.moment := by
    have x := al.put
    have y := cl.put
    rw [a.put_eq, f t le_rfl, m] at x
    rw [c.put_eq] at y
    linarith
  have ac : a = c := SLaw.call_ext fun s => by
    rcases le_total t s with g|g
    · exact f s g
    · have q := (al.mono g).put.trans (cl.mono g).put.symm
      rwa [a.put_eq, c.put_eq, p, m, sub_left_inj] at q
  rw [ac] at e
  exact ⟨ac, SLaw.call_ext fun s => by simpa using congrArg (·.call s) e⟩

open MeasureTheory

lemma _root_.OAI.NumberTheory.BSD.RADCOM.SLaw.upper_restrict_Iio (a : SLaw) (t) : (a.restrict (Iio t)).Upper t :=
  (ae_restrict_mem measurableSet_Iio).mono fun _ h => le_of_lt h

lemma Segment.split_hi (h : D.Segment a b) (t) :
    D.seg a ((D.onSeg a b).hi t) = (D.seg a b).restrict (Set.Ici t) ∧
    D.seg ((D.onSeg a b).hi t) b = (D.seg a b).restrict (Iio t) := by
  have o := h.closedLaw.hi_opt t
  have l := h.pre o.1
  have r := h.post o.1
  obtain ⟨hl,hr⟩ := (l.opt_iff r).mp o
  refine SLaw.unique_split ?_ hl hr (SLaw.lower_restrict_Ici ..)
    (SLaw.upper_restrict_Iio ..) ?_
  · rw [← l.add r o, ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
  · rw [l.mass, SLaw.mass_restrict, h.Ici]

end OAI.NumberTheory.BSD.RADCOM.Deg
