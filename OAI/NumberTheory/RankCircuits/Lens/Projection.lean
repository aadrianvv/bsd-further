/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.RadialShare
public import OAI.NumberTheory.RankCircuits.Lens.RadialModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace RadialModel
open HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y Z : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}
variable {L : Slot} {P : RadialView X} {E : RadialView Y}
variable (r : RadialModel B R L P E)
include r
variable {s : Slot} {q : Y ⟶ₕ Z}

theorem project_spread (via_slice : q.comp (E.slice s.a s.b) = q) (U : X.Sub) :
    q.image (R U) ≤ q.image (R (P.spread s U)) := by
  conv_lhs => rw [← via_slice,q.image_comp]
  exact q.image_mono (r.slice s.a s.b U)

/-- Upper estimate via kernel containing a known space. -/
theorem project_upper (via_slice : q.comp (E.slice s.a s.b) = q)
    {A : Y.Sub} (ker : A ≤ q.ker) (U : X.Sub) :
    (q.image (R U)).dim ≤ (R (P.spread s U)).leak A := by
  apply le_trans (Sub.dim_mono (r.project_spread via_slice U))
  rw [← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
  exact Sub.leak_anti_right _ ker

/-- Lower estimate via kernel contained (upon slicing) in a known space. -/
theorem project_lower {A : Y.Sub} (ker : (E.slice s.a s.b).image q.ker ≤ A)
    (U : X.Sub) :
    (R (P.hard s U)).leak A ≤ (q.image (R U)).dim := by
  apply le_trans (Sub.leak_mono_left (r.le_slice s.lt.le U) _)
  rw [Hom.leak_image,← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
  exact Sub.leak_anti_right _ (Hom.image_le.mp ker)

end RadialModel
end OAI.NumberTheory.RankCircuits.Square
