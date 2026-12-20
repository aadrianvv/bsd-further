/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.LandSys

/-!
# Anchors of a hosted system and canonical inclusion into the upgrade

A hosting induces anchors. All images fit, so decode into the landing system.
We get an isometric morphism on generic states, preserving also solar-image
distances; height may drop.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν} {U : Upgrade T}
variable {A : Reg s}

namespace Site
variable {F : Frame} {W : Web F} {r : Recode (frame s) F}
variable {G H : Geo s} (i : Site G W r)

lemma size_apply (x : G A) : size (i x) = size x := by rw [size, ← i.zero, i.dist]; rfl

lemma center (x : G A) : Center (i x) := by
  rw [Center, ← W.size_act (r.zip A A) (_ ⊗ᵍ _), ← i.tensor, size_apply, size_apply, size_sq_tensor]
  ring

/-- Anchors induced by the site embedding. -/
def anchors : Anchors W r 1 where
  line _ t := i (anchor t)
  zero _ := by simp
  center _ _ := i.center _
  speed A _ _ := by rw [i.dist, dist_anchor, G.rate_eq, one_mul, mul_comm]
  act _ _ := by rw [← i.act, Gate.act_anchor]
  ten _ _ _ := by rw [← i.tensor, tensor_anchor]
  control f _ _ h := by rw [← i.tensor, ← i.act]; exact congrArg _ (G.control f h)

/-- Continue embedding via a centered embedding. -/
abbrev through [CompleteCat W] {J : Frame} {V : Web J} {k : Recode F J}
    (e : CEmb W V k) : Site G V (r.trans k) where
  apply x := e.pt (i x)
  zero := (congrArg _ i.zero).trans (e.zero _)
  dist x y := (e.dist (i.center x) (i.center y)).trans (i.dist x y)
  act _ _ := (congrArg _ (i.act ..)).trans (e.act _ (i.center _))
  tensor _ _ := (congrArg _ (i.tensor ..)).trans (Extract.pushTen _ _ (i.center _) (i.center _))

end Site

namespace Hosting

open Extract
variable {S : Sys s ν} (h : Hosting S T)

/-- The stage upgrade rehosts everything the stage hosted. -/
abbrev through {T' : Stage ν} (e : Step T T') : Hosting S T' where
  r := h.r.trans e.r
  gen := h.gen.through e.gen
  loc v := (h.loc v).through (e.loc v)
  solar v x := (congrArg _ (h.solar v x)).trans (e.solar v (h.gen.center x))
  height x := (e.height (h.gen.center x)).trans (h.height x)

variable (U)

end Hosting

end OAI.NumberTheory.HeckeWeil.Ent
