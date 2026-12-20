/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Tight
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Weave.Equivariant
public import OAI.NumberTheory.RankCircuits.WFlags.Wear

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

theorem _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Flag.Fits.mod_lift
    {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X : V.Flag}
    (hx : X.Fits g) (f : V.Sub → G.R)
    (h : ∀ t, g.Mod (f (X.cut t)).val) (l : Legal f := by legal) :
    g.Mod (X.lift f).val := by
  by_cases e : g ≤ G
  swap; · exact (X.lift f).mod.mono (le_of_not_ge e)
  obtain ⟨a, nn, m, b⟩ := hx.bound
  have n := m.mono e
  have hm : g.Mod (lineInt (-a) a (fun t => f (X.cut t)) n.neg n).val := by
    unfold lineInt
    have := Scale.line_mass_approx n.neg n
    vfocus_sum +side
    · intro t; exact h t
    · legal
    · rtrop only [this, m, e]
  have x := h (-a)
  have y := h (a+1)
  rw [b.low le_rfl] at x
  rw [b.high (by cash only)] at y
  rw [b.lift (by cash only [nn]) f n.neg n l]
  rtrop only [x, y, hm, m, e]

variable {z : Station} (k : Setup z)

variable (s : Slot)

/-- Global height. -/
def height (X : k.space.Flag) := -k.globalSec.dg X / z.G.res k.len

/-- Integrated debt. -/
def deficit (X : k.space.Flag) := X.lift k.debt

/-- Slot energy, vertical units. -/
def energy (U : (z.X s).Flag) := -(k.body s 0).dg U / z.G.res s.mu

/-- Slot energy in horizontal units. -/
def hEnergy (U : (z.X s).Flag) := -(k.body s 0).dg U / z.G.res s.nu

/-- Bounded global flag with fixed cuts. -/
structure FixedFlag (X : k.space.Flag) : Prop where
  fits : X.Fits k.f
  cut (t) : k.Fixed (X.cut t)

/-- Bounded slot flag with affordable cuts. -/
structure PaidFlag (U : (z.X s).Flag) : Prop where
  fits : U.Fits k.f
  cut (t) : k.Paid s (U.cut t)

/-- Bounded global flag with clean cuts. -/
structure CleanFlag (C : ℝˢ) (X : k.space.Flag) : Prop where
  fits : X.Fits k.f
  cut (t) : k.Clean C (X.cut t)

/-- U depicts global flag X at the slot. -/
structure Portrait (X : k.space.Flag) (U : (z.X s).Flag) : Prop where
  globalFits : X.Fits k.f
  fits : U.Fits k.f
  cut (t) : k.Depicts s (X.cut t) (U.cut t)

variable {k s}
variable {X Y : k.space.Flag} {U V : (z.X s).Flag} {C : ℝˢ}

theorem CleanFlag.fixed (h : k.CleanFlag C X) : k.FixedFlag X :=
  ⟨h.fits, fun t => (h.cut t).fixed⟩

theorem Portrait.fixed (h : k.Portrait s X U) : k.FixedFlag X :=
  ⟨h.globalFits, fun t => (h.cut t).fixed⟩

theorem Portrait.paid (h : k.Portrait s X U) : k.PaidFlag s U :=
  ⟨h.fits, fun t => (h.cut t).paid⟩

variable {r : ℝˢ} {mr : z.G.Mod r}

theorem Portrait.shift (h : k.Portrait s X U) (m : k.f.Mod r) :
    k.Portrait s (X.shift r mr) (U.shift r mr) := by
  refine ⟨h.globalFits.shift m, h.fits.shift m, fun t => ?_⟩
  rw [Flag.cut_shift, Flag.cut_shift]; exact h.cut _

variable (k)

theorem height_shift (X) (m : z.G.Mod r) : k.height (X.shift r m) = k.height X := by
  unfold height
  rw [k.globalSec.dg_shift X r m, k.globalSec_vol, mul_zero, add_zero]

theorem height_nonneg (X) : 0 ≤ k.height X := by
  refine div_nonneg (neg_nonneg.mpr ?_) (by rtrop only)
  layer t
  rw [Flag.cut_zero]
  split
  · rw [Bundle.d_top, k.globalSec_vol, sub_zero]; exact k.globalSec_upper _
  · rw [Bundle.d_bot, sub_zero]; exact k.globalSec_upper _

variable {k}

theorem FixedFlag.deficit_nonneg [Tight] (h : k.FixedFlag X) :
    0 ≤ₐ[z.G.res k.W.v] k.deficit X := by
  unfold deficit
  layer t
  by_cases m : k.f.Mod t
  · have d0 : k.debt ((0 : k.space.Flag).cut t) = 0 := by
      rw [Flag.cut_zero]
      split
      · exact k.debt_top
      · exact k.debt_bot
    rw [d0, sub_zero]
    right
    rtrop only [debt_nonneg (h.cut t), m]
  · rw [h.fits.far m, sub_self]
    left; exact le_rfl

end OAI.NumberTheory.RankCircuits.SQ.Setup
