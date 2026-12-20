/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Core

/-!
# Completing a grid depends just on its raw data on nodes

In particular literal idempotence, including out-of-domain arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet}

/-- Agreement in all raw data at the given faces.
For restrictions only the source face need be in the given collection. -/
structure AgreeNodes (W : Grid T C) (d : Face → Prop) (Z : Grid T C) : Prop where
  wall {F} : d F → W.wall F = Z.wall F
  mark {F} : d F → W.mark F = Z.mark F
  res {F} : d F → W.res F = Z.res F

theorem agreeNodes_complete (W : Grid T C) (d : Face → Prop) :
    (W.complete d).AgreeNodes d W where
  wall h := W.complete_wall h
  mark h := W.complete_mark h
  res h := W.complete_res h

variable {d d' : Face → Prop} {W Z : Grid T C}

theorem AgreeNodes.X (h : W.AgreeNodes d Z) {F} (n : d F) : W.X F = Z.X F :=
  congrArg WallRep.X (h.wall n)

theorem AgreeNodes.d_eq (h : W.AgreeNodes d Z) {F} (n : d F) : W.d F = Z.d F :=
  congrArg WallRep.d (h.wall n)

theorem AgreeNodes.freeze (h : W.AgreeNodes d Z) (F A) (g : ∀ ⦃G⦄, d' G → d (F ∪ G)) :
    (W.freeze F A).AgreeNodes d' (Z.freeze F A) where
  wall {G} n := by
    simp only [Grid.freeze, Grid.reindex]
    rw [h.X (g n), h.d_eq (g n)]
  mark {G} n := by simp only [Grid.freeze, Grid.reindex, h.mark (g n)]
  res {G} n := by simp only [Grid.freeze, Grid.reindex, h.res (g n)]

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
