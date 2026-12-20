/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Ceiling
public import OAI.NumberTheory.RankCircuits.WFlags.CoatGap
public import OAI.NumberTheory.RankCircuits.WFlags.PassagePlus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace Ceiling

end Ceiling

namespace SQ.Setup
open Square Square.Curve
open scoped Square.CastFees

variable [Passage] [PassagePlus]
variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}
variable (hs : s.Good k.f) (hx : k.f.Mod x)
variable {F : (z.X s).Flag} (hf : F.Fits k.f)
include hs hx hf

lemma dg_body_le (cost : k.f.Mod ((k.body s x).dg F)) :
    (k.body s x).dg F ≤ₐ[k.f.v] (z.slot s x k.base).dg F := by
  have g := (k.ceiling_body le_rfl hs hx).pass hf cost (W:=k.W) (by trop) (by trop)
    (fun U => (k.body s x).d U - (z.slot s x k.base).d U)
    (by simp; rtrop)
    (by rw [Bundle.d_top,Bundle.d_top]; rtrop only [k.body_vol hs hx])
    (fun U => by rtrop only [k.gap_degree hs hx U])
    (fun y m => by
      have a := PassagePlus.le k hs hx (U := F.cut y) (by
        rtrop only [m,k.gap_degree hs hx (F.cut y)])
      rtrop only [a])
  rw [F.lift_sub _ _] at g
  unfold Bundle.dg
  rtrop only [g]

lemma dg_via_stable {q : Scale} (lo : k.Ω < q) (hi : q ≤ z.G)
    (stable : ∀ y, (∀ u, q.Tiny (F.leak u F) →
      k.Ω.Tiny ((u.image (F.cut y)).leak (F.cut y))) → z.Stable s k.Ω (F.cut y))
    (cost : k.f.Mod ((z.slot s x k.base).dg F)) :
    (k.body s x).dg F =ₐ[k.f.v] (z.slot s x k.base).dg F := by
  have c : Ceiling k.f (fun U => (z.slot s x k.base).d U) :=
    k.ceiling_base (by trop) (by trop) hx
  have g := c.pass_buffer hf cost (by rw [z.dim_X (by trop)]; rtrop)
    (W:=k.W) (by trop) (by trop) lo hi
    (fun U => (z.slot s x k.base).d U - (k.body s x).d U)
    (by simp; rtrop)
    (by rw [Bundle.d_top,Bundle.d_top]; rtrop only [k.body_vol hs hx])
    (fun U => by rtrop only [k.gap_degree hs hx U])
    (fun y m r => by rtrop only [PassagePlus.ge k hs hx (stable y r) m])
  rw [F.lift_sub _ _] at g
  change (z.slot s x k.base).dg F - (k.body s x).dg F ≤ₐ[_] _ at g
  have u : k.f.Mod (max ((k.body s x).dg F) 0 : z.G.R) :=
    (k.ceiling_body le_rfl hs hx).mod_lift_pos hf
  rtrop only [g,k.dg_body_le hs hx hf (by rtrop only [g,u,cost])]


lemma dg_of_stable (stable : ∀ y, z.Stable s k.Ω (F.cut y))
    (cost : k.f.Mod ((z.slot s x k.base).dg F)) :
    (k.body s x).dg F =ₐ[k.f.v] (z.slot s x k.base).dg F :=
  k.dg_via_stable hs hx hf (by trop) le_rfl (fun y _ => stable y) cost

end SQ.Setup
end OAI.NumberTheory.RankCircuits
