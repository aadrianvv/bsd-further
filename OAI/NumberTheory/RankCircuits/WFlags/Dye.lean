/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Basic
public import OAI.NumberTheory.RankCircuits.Flags.Chart
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace HX.CutMap

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {X : C.Obj} {Y : H.Obj}
variable (f : CutMap X Y) (k : G.R)

/-- Rescaling of subobject dimensions by a common factor. -/
def Homothetic := ∀ u : X.Sub, (f u).dim = k * u.dim

namespace Homothetic

variable {f k} (h : f.Homothetic k)
include h

lemma dim (u) : (f u).dim = k * u.dim := h u

lemma total : Y.dim = k * X.dim := by simpa [f.top] using h ⊤

lemma meet (u v) :
    k * (u ⊓ v).dim ≤ (f u ⊓ f v).dim := by
  rw [←h]
  exact Sub.dim_mono (le_inf (f.mono inf_le_left) (f.mono inf_le_right))

lemma leak (u v) : (f u).leak (f v) ≤ k * u.leak v := by
  rw [Sub.leak,Sub.leak,h u,mul_sub]
  gcongr; exact h.meet _ _

variable (F B : X.Flag)

lemma over : (f.map F).over (f.map B) ≤ k * F.over B := by
  layer x; exact h.leak _ _

lemma tr : (f.map F).tr = k * F.tr := by
  layer x
  rw [cut_map,←map_zero f,cut_map,h,h,mul_sub]

lemma meet_eq {u v} (com : u ≤ v ∨ v ≤ u) :
    (f u ⊓ f v).dim = k * (u ⊓ v).dim := by
  rcases com with l|l
  · rw [inf_of_le_left l, inf_of_le_left (f.mono l), h]
  · rw [inf_of_le_right l, inf_of_le_right (f.mono l), h]

lemma moment (u) : k * F.moment u ≤ (f.map F).moment (f u) := by
  unfold Flag.moment
  layer x
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.meet_eq (v := (0:X.Flag).cut x)
    (by rw [Flag.cut_zero]; split <;> simp)]
  exact sub_le_sub_right (h.meet ..) _

lemma moment_zero (x) :
    (f.map F).moment (f ((0:X.Flag).cut x)) = k * F.moment ((0:X.Flag).cut x) := by
  rw [Flag.cut_zero]; split
  · simp [f.top,h.tr]
  · simp [f.bot]

lemma pair : k * F.pair B ≤ (f.map F).pair (f.map B) := by
  unfold Flag.pair
  layer x
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.moment_zero]
  exact sub_le_sub_right (h.moment ..) _

lemma pair_exact (e : ∀ x y,
      f (F.cut x) ⊓ f (B.cut y) = f (F.cut x ⊓ B.cut y)) :
    (f.map F).pair (f.map B) = k * F.pair B := by
  unfold Flag.pair
  layer x
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.moment_zero]
  congr 1
  unfold Flag.moment
  layer y
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.meet_eq (v := (0:X.Flag).cut y)
    (by rw [Flag.cut_zero]; split <;> simp), e x y,h]

lemma pair_self : (f.map F).pair (f.map F) = k * F.pair F := by
  apply h.pair_exact
  intro x y
  rcases le_total x y with l | l
  · rw [inf_of_le_right (F.antitone l),inf_of_le_right (f.mono (F.antitone l))]
  · rw [inf_of_le_left (F.antitone l),inf_of_le_left (f.mono (F.antitone l))]

end Homothetic
end HX.CutMap

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

variable [W.Sound] (hp : p ∈ t.primes)

include hp
variable (F B : X.Flag)

lemma dy_scale (x m) : a.dy p (F.scale x m) = (a.dy p F).scale x m := by
  rw [a.dy_eq hp,a.dy_eq hp,CutMap.map_scale]

omit hp

variable {a b F}
variable {f : X ⟶ₕ Y} {f' : X' p ⟶ₕ Y' p}

lemma Spec.dy_move {u : X ≃ₕ Y} {v : X' p ≃ₕ Y' p}
    (h : a.Spec b p u.hom v.hom) (F : X.Flag) :
    b.dy p (u.move F) = v.move (a.dy p F) := by
  ext1 x
  rw [cut_dy b h.mem,Iso.cut_move,Iso.cut_move,cut_dy a h.mem,h.red_eq v.injective]

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
