/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Step
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Stability of simplicity under mixing and descent
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)

section
variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

lemma glue_mem {A : ι → L} (h : ∀ i, A i ∈ D) : b.glue A ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.infClosed (hb i) (h i)

lemma mask_mem (s : Set ι) : b.mask s ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.supClosed.iSup_mem hD.bot_mem fun _ => hb i

lemma grade_mem [LinearOrder ι] {X} (h : X ∈ D) : b.grade X ∈ D :=
  b.glue_mem hD hb fun _ => hD.supClosed (b.mask_mem hD hb _) h
end

variable [FlagTheory.{u}]

variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

variable [LinearOrder ι]

lemma simpleOn_grF {x} (hx : SimpleOn D x) : SimpleOn D (b.grF x) :=
  hx.push b.grade_grade.toPush fun _ => b.grade_mem hD hb

end OAI.NumberTheory.ShaFiniteness.Blocks
