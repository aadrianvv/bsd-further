/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Ramp.Errand
public import OAI.NumberTheory.RankCircuits.NSA.Sections

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

abbrev Schema (E : EC.Env) := ISections (fun r : Row => Arm E (rowLevel r))

variable {E : EC.Env}

@[internal] def chartArm (a : Schema E) (r : Row) : Arm E (rowLevel r) :=
  ★(a r)

/-- Radius of a grid shift on row r, after the schema basis.
Integer center radius (max norm), not divided by side. -/
@[internal] def drift (a : Schema E) (r : Row) (z : GridM E) : ℝˢ :=
  radius (coord (chartArm a r) (chop (rowLevel r) z))
