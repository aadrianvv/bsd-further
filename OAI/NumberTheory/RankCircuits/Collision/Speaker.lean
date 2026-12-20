/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Maps
public import OAI.NumberTheory.RankCircuits.Collision.Book

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
variable {S : NSA.Obj.{0}}

lemma moment_kernel {f : V ⟶ₕ W} (p : f.Surjective) (X : V.Flag) :
    X.moment f.ker = X.tr - (p.push X).tr := by
  unfold Flag.moment
  layer t
  rw [p.cut_push, ← p.push_zero, p.cut_push]
  rw [inf_comm f.ker, inf_comm f.ker]
  linarith [f.dim_inf_ker_add_image (X.cut t),
    f.dim_inf_ker_add_image ((0 : V.Flag).cut t)]

lemma Hears.split {X : V.Flag} {Y : W.Flag} {f : V ⟶ₕ W} {l : W ⟶ₕ V}
    (h : Hears g X f Y) (k : Hears g Y l X)
    (p : f.Surjective) (e : f.comp l = Hom.id _) :
    g.Tiny ((p.push X).d₁ Y) := by
  have a := k.trans (via (p.via_push X))
  unfold Hears at a; rw [e, Flag.leak_id] at a
  rw [Flag.d₁, p.over_push_eq]
  rtrop only [a,h]

end OAI.NumberTheory.RankCircuits.Collision
