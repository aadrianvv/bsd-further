/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Settled
public import OAI.NumberTheory.RankCircuits.Weave.Soft

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open Obj.Flag

namespace RadialView.Pieced

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {P : RadialView V}
variable {g : Scale} {X Y : V.Flag}

theorem soft (x : P.Pieced g X) (t) : X.SoftVia g (P t) X := x t

theorem of_cut (x : X.Fits g) (e : ∀ t, P.Split g (X.cut t)) :
    P.Pieced g X :=
  fun i => SoftVia.of_cut x x fun t => e t i

theorem sup (x : P.Pieced g X) (y : P.Pieced g Y) :
    P.Pieced g (X ⊔ Y) :=
  fun i => (x.soft i).sup (y.soft i)

theorem shift (x : P.Pieced g X) (a ma) :
    P.Pieced g (X.shift a ma) :=
  fun i => (x.soft i).shift a ma

end RadialView.Pieced
end OAI.NumberTheory.RankCircuits.Square
