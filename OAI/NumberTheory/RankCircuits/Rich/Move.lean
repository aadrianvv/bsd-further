/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Zip
public import OAI.NumberTheory.RankCircuits.Rich.Image
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

@[rich] theorem rich_move {w : I → C.Obj} {u : ∀ i, v i ≃ₕ w i} (hw : Petit w)
    (hu : Richly (fun i => (u i).hom.graph)) (hx : Richly x) :
    Richly (fun i => (u i).move (x i)) := by
  have := petit_ambient hx
  refine rich_map (f := fun i => (u i).cutMap) hw ?_ hx
  change SendsRich (fun i => (u i).hom.image)
  rich

variable {a : ∀ i, (v i).Aut}

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
