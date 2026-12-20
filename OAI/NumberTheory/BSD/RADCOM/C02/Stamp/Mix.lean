/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour

/-!
# Common quote survives mixing
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {P : Type} {ν : P → ℝ} {R : C02.Rhythm ν} {V : Venue R I D}

end OAI.NumberTheory.BSD.RADCOM.Stamp
