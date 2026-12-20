/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Topology
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-!
# Internal SPD operations

Transfer larger statements as needed with `standardize`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w


@[internal] def HSPD (I : Obj) : Obj := ★(SPD I)

variable {I : Obj}

variable [HIdx I]

instance : One (HSPD I) := ⟨★ᵢ[I](1)⟩
instance : Inv (HSPD I) := ⟨fun p => ★ᵢ[I](p⁻¹)⟩

@[internal] def ppull (p : HSPD I) (g : HGL I ℝ) : HSPD I := ★ᵢ[I](p.pull g)

@[internal] def pscale (p : HSPD I) (c : ℝˢ) : HSPD I := ★ᵢ[I](p.scale c)

variable (p q : HSPD I)

end OAI.NumberTheory.RankCircuits.NSA
