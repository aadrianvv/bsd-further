/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.GL
public import OAI.NumberTheory.RankCircuits.LT.Amp.Texture
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Ade

open Filter Topology
open XL.Auto GL2

open Amp
variable {K : Type} [Field K] [NumberField K]

variable {D : Amp (GL2 (Ade K))}

/-- Texture supported at the archimedean factors. -/
def ArchTexture (D : Amp (GL2 (Ade K))) : Prop :=
  (placeG K).Texture (Set.range (Spot.place (K := K) (r := none))) D

lemma ArchTexture.smooth (h : ArchTexture D)
    {A : Amp (GL2 (Ade K))} (l : leftLevel K (D*A)) : (D*A).Smooth := by
  unfold ArchTexture at h
  refine h.smooth_of_left ((level_iff.mp l).mono (fun g hg h => hg ?_))
  refine B.ext_readG fun v => ?_
  rw [map_one]
  exact h v.place (not_not.mpr (Set.mem_range_self v))

lemma archTexture_prod
    (U : ∀ v : Spot K none, Amp (GL2 v.F)) (h : ∀ v, (U v).Smooth)
    (c : ((Finset.univ : Finset (Spot K none)) : Set (Spot K none)).Pairwise
      (Function.onFun Commute (fun v => (U v).push v.place.postG))) :
    ArchTexture (Finset.univ.noncommProd (fun v => (U v).push v.place.postG) c) := by
  unfold ArchTexture
  rw [← Set.image_univ, ← Finset.coe_univ]
  exact Bank.texture_noncommProd _ _ (by intro v w e; simpa using e) _
    (fun v _ => (placeG K).texture_singleton v.place (h v)) c

end OAI.NumberTheory.RankCircuits.LT.Ade
