/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace RadialView
variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {P : RadialView X} {s t : Slot} {U : X.Sub}

theorem On.lenShare_full (p : P.On s.a s.b) (U : X.Sub) :
    P.lenShare s U = U.dim.val / s.mu := by
  rw [lenShare,← Scale.R.val_sub,p.lenUp_full]

/-- With radial stability on a hit, its ordinary-length share can be
computed using the projection there. -/
theorem Locked.lenShare (h : P.Locked g t U) (p : P.On s.a s.b)
    (m : g.Mod t.mu⁻¹) :
    P.lenShare t U =ₐ[g.v] (P.spread t U).dim.val / t.mu := by
  have l : (P.hard t U).dim ≤ _ := Obj.Sub.dim_mono (p.le_gain U t.lt.le)
  have r : _ ≤ (P.spread t U).dim := Obj.Sub.dim_mono (P.gain_le U t.a t.b)
  have e : (P.gain U t.a t.b).dim.val =ₐ[g.v] (P.spread t U).dim.val := by
    rtrop only [l,r,h.close p]
  rw [RadialView.lenShare,← Scale.R.val_sub,p.len_increment U t.lt.le,div_eq_mul_inv,div_eq_mul_inv]
  exact e.mul_right m

namespace Sized
variable {k : G.R}

theorem length_sized (p : P.Sized s k) (hs : s.Mod G) (U : X.Sub) : U.dim.val ≼ s.mu := by
  have u : U ≤ (P.slice s.a s.b).range := by
    rw [p.slice_all]; intro a x _
    exact Hom.mem_range.mpr ⟨x,by simp⟩
  simpa [s.muOn_full] using p.dim_density hs s.full u

end Sized
end RadialView

end OAI.NumberTheory.RankCircuits.Square
