/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Basic

/-!
# Regular, free and test flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Metric]

structure RegularF (A : W.C.Ob) (x : W.G.Back.NFlag) : Prop where
  host : x.host = W.H A
  regular (t : ℝ) : W.Regular A (x.cut t)

/-- Regular simple flag. -/
structure StepF (A : W.C.Ob) (x : W.G.Back.NFlag) : Prop extends W.RegularF A x where
  simple : x.Simple

structure FreeF (A : W.C.Ob) (x : W.G.Back.NFlag) : Prop where
  host : x.host = W.H A
  free (t : ℝ) : W.Free A (x.cut t)

/-- Free simple flag. -/
structure TestF (A : W.C.Ob) (x : W.G.Back.NFlag) : Prop extends W.FreeF A x where
  simple : x.Simple

variable {W} {A : W.C.Ob} {x : W.G.Back.NFlag}

theorem RegularF.bundle (hx : W.RegularF A x) : W.Bundle A :=
  (hx.regular 0).bundle

theorem FreeF.neutral (hx : W.FreeF A x) : W.Neutral A :=
  (hx.free 0).neutral

theorem FreeF.regular (hx : W.FreeF A x) (t : ℝ) : W.Regular A (x.cut t) :=
  (hx.free t).toRegular

theorem FreeF.toRegularF (hx : W.FreeF A x) : W.RegularF A x :=
  ⟨hx.host, hx.regular⟩

theorem TestF.toStepF (hx : W.TestF A x) : W.StepF A x :=
  ⟨hx.toRegularF, hx.simple⟩

attribute [wt_fwd] RegularF.host RegularF.bundle RegularF.regular
attribute [wt_fwd] FreeF.host FreeF.neutral FreeF.free
attribute [wt_fwd] StepF.toRegularF StepF.simple TestF.toFreeF TestF.simple
attribute [wt 100] FreeF.toRegularF TestF.toStepF

end OAI.NumberTheory.BSD.RADCOM.Coh
