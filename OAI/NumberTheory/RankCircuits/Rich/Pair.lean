/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair
public import OAI.NumberTheory.RankCircuits.Rich.Lift
public import OAI.NumberTheory.RankCircuits.Rich.Cone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

@[rich] theorem twoway_moment {u : ∀ i, (v i).Sub} (hx : Richly x) (hu : Richly u) :
    TwoWay (fun i => (x i).moment (u i)) := by
  unfold moment
  have := petit_ambient hx
  rich

@[rich] theorem twoway_pair (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).pair (y i)) := by unfold pair; rich

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
