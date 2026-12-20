/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Rate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open RateGrid
open scoped Tally

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X : C.Obj}

/-- Horizontal length.
Upper mesh integral of dimensions of radial prefix projections. -/
def hl (P : RadialView X) (s : Slot) (U : X.Sub) : G.R :=
  s.hrate G * avg G (fun i => ((P (s.fcut (l i))).image U).dim)

/-- Lower companion to horizontal length.
Same upper mesh sum with intersection instead of image. -/
def hl' (P : RadialView X) (s : Slot) (U : X.Sub) : G.R :=
  s.hrate G * avg G (fun i => (U ⊓ (P (s.fcut (l i))).range).dim)

@[legal] theorem legal_hl : Legal (@hl G _ C) := by unfold hl; legal

namespace On
variable {P : RadialView X} {U V : X.Sub}

theorem hl_sum (p : P.On s.a s.b) (U : X.Sub) :
    P.hl s U = (s.hrate G / N G) *
      Scale.sum (fun i : Index G => ((P (s.fcut (l i))).image U).dim) := by
  have lp : Legal P := p.legal
  rw [hl, avg_eq_sum (by legal)]
  cash

theorem hl_bot (p : P.On s.a s.b) : P.hl s ⊥ = 0 := by
  have lp : Legal P := p.legal
  unfold hl; focus_sum
  intro; simp

theorem hl'_bot (p : P.On s.a s.b) : P.hl' s ⊥ = 0 := by
  have lp : Legal P := p.legal
  unfold hl'; focus_sum
  intro; simp

theorem hl'_le (p : P.On s.a s.b) (U : X.Sub) : P.hl' s U ≤ P.hl s U := by
  have lp : Legal P := p.legal
  unfold hl hl'; focus_sum
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono ((p.proj _).inf_range U)) (s.hrate_nonneg G)

theorem hl_mono (p : P.On s.a s.b) (h : U ≤ V) : P.hl s U ≤ P.hl s V := by
  have lp : Legal P := p.legal
  unfold hl; focus_sum
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono (Hom.image_mono _ h)) (s.hrate_nonneg G)

theorem hl'_mono (p : P.On s.a s.b) (h : U ≤ V) : P.hl' s U ≤ P.hl' s V := by
  have lp : Legal P := p.legal
  unfold hl'; focus_sum
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono (inf_le_inf_right _ h)) (s.hrate_nonneg G)

theorem hl_nonneg (p : P.On s.a s.b) (U : X.Sub) : 0 ≤ P.hl s U := by
  rw [← p.hl_bot]; exact p.hl_mono bot_le

theorem hl'_nonneg (p : P.On s.a s.b) (U : X.Sub) : 0 ≤ P.hl' s U := by
  rw [← p.hl'_bot]; exact p.hl'_mono bot_le

theorem hl_leak (p : P.On s.a s.b) (hs : s.InRange G) (U V : X.Sub) :
    P.hl s U - P.hl s V ≤ G.res s.a⁻¹ * U.leak V := by
  have lp : Legal P := p.legal
  rw [← hs.hrate]
  unfold hl; focus_sum
  intro i
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  exact le_trans (sub_le_iff_le_add'.mpr (Obj.Sub.dim_le_add_leak ..))
    (Hom.leak_image_le ..)

theorem hl_slope_upper (p : P.On s.a s.b) (hs : s.InRange G) (h : U ≤ V) :
    P.hl s V - P.hl s U ≤ G.res s.a⁻¹ * (V.dim - U.dim) := by
  simpa [Obj.Sub.leak, inf_eq_right.mpr h] using p.hl_leak hs V U

theorem hl_slope_lower (p : P.On s.a s.b) (hs : s.InRange G) (h : U ≤ V) :
    G.res s.b⁻¹ * (V.dim - U.dim) ≤ P.hl s V - P.hl s U := by
  have lp : Legal P := p.legal
  rw [← hs.avg_fraction s.lt.le]
  unfold hl; focus_sum
  intro i
  rw [mul_assoc,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (l i) (s.a/s.b) with hi | hi
  · rw [p.of_ge (Slot.fcut_of_le s.lt.le le_rfl hi)]
    have e (U : X.Sub) : (Hom.id X).image U = U := by ext; simp [hx_mem]
    rw [e,e]
    cash [Obj.Sub.dim_mono h, fraction_bounds (s.a/s.b) i]
  · rw [fraction_zero hi,zero_mul]
    exact sub_nonneg.mpr (Obj.Sub.dim_mono (Hom.image_mono _ h))

theorem hl_le (p : P.On s.a s.b) (hs : s.InRange G) (U : X.Sub) :
    P.hl s U ≤ G.res s.a⁻¹ * U.dim := by
  simpa [p.hl_bot] using p.hl_slope_upper hs (bot_le (a:=U))

theorem hl_ge (p : P.On s.a s.b) (hs : s.InRange G) (U : X.Sub) :
    G.res s.b⁻¹ * U.dim ≤ P.hl s U := by
  simpa [p.hl_bot] using p.hl_slope_lower hs (bot_le (a:=U))

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
