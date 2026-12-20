/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.WAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum
open scoped NumberField

variable {S : Scene} {K α β : Type} [Field K] [NumberField K] {P : Setup K S}
  {x : Desk P α} {y : Desk P β} [WAPI]

section
variable [IsGalois ℚ K] {f : α → 𝓞 K} {g : β → 𝓞 K}

end

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
