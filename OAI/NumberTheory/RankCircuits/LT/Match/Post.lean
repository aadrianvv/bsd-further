/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Match.Local
public import OAI.NumberTheory.RankCircuits.LT.Amp.Routes

/-! Posting is local. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open XL.Auto

variable {K : Type} [Field K] [NumberField K]

lemma Rooted.postG (v : Place K) (g : GL2 v.F) :
    Rooted {v} (v.postG g) :=
  fun _ hw => Place.readG_postG_of_ne hw g

lemma Amp.Local.postG (v : Place K) (A : Amp (GL2 v.F)) :
    (A.push v.postG).Local {v} :=
  (A.within_univ.push _).mono (by rintro _ ⟨_,_,rfl⟩; exact Rooted.postG _ _)

end OAI.NumberTheory.RankCircuits.LT
