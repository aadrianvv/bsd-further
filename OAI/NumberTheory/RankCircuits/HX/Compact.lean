/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth
public import OAI.NumberTheory.RankCircuits.Flags.Covered
public import OAI.NumberTheory.RankCircuits.Flags.Flag

/-!
# Compactness of subspaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

/-- Optimizer property for rich penalties on subspaces.

OAI.NumberTheory.EllipticRank: no compact cover assumption as in the seed.
This class is just a wrapper around FullStock. Keeping the
Compact interface for downstream elaboration (including to
avoid widespread term & instance search changes). -/
class Compact {G : Scale} {kx : Sig G} (C : HX G kx) : Prop extends C.FullStock where

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj}

end OAI.NumberTheory.RankCircuits.HX
