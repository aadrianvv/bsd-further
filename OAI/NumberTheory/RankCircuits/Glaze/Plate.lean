/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank changes: station.
public import OAI.NumberTheory.RankCircuits.Glaze.Spiral
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Archive)

abbrev scope : z.main.Scope := ⟨hiSlot.mu, by trop⟩

/-- Real High matrix syntax. -/
abbrev realGrid := z.main.realGrid

abbrev Focused (M : z.realGrid) := z.scope.Focused M

/-- Arch real action. -/
def projector (M : z.realGrid) : z.High.carrier.End := z.scope.project M

end OAI.NumberTheory.RankCircuits.Archive
