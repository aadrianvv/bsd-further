/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Display
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ball
public import OAI.NumberTheory.RankCircuits.LT.Amp.Finite

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable (K : Type) [Field K] [NumberField K] (r : Row)

def Ade.rowDisplay : Display (Ade K) (B K) where
  get := Ade.get
  int := B.int K
  ext := Ade.ext
  fill x h := ⟨Ade.mk x h, fun _ => Ade.mk_apply ..⟩
  tendsto := Ade.tendsto

def Ade.placeDisplay : Display (Ade K) (fun v : Place K => v.F) where
  get v := v.read
  int v := v.int
  ext := Ade.ext_place
  fill := Ade.mk_place
  tendsto := Ade.tendsto_place

namespace Ade

abbrev rowG : Bank (GL2 (Ade K)) (fun r : Row => GL2 (B K r)) where
  get := getG
  send := postG
  std := B.ballG K
  compact_std _ := B.ballG_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_open)
  get_send _ := getG_postG
  get_send_of_ne := getG_postG_of_ne
  ext := ext_getG
  fill := (rowDisplay K).fillG (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))
  tendsto' := (rowDisplay K).tendstoG (cofinite_row.mpr (Eventually.of_forall fun _ => B.ballG_some))

abbrev placeG : Bank (GL2 (Ade K)) (fun v : Place K => GL2 v.F) where
  get v := v.readG
  send v := v.postG
  std v := v.ballG
  compact_std := Place.ballG_compact
  open_std := Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_open)
  get_send := Place.readG_postG
  get_send_of_ne := Place.readG_postG_of_ne
  ext := ext_readG
  fill := (placeDisplay K).fillG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)
  tendsto' := (placeDisplay K).tendstoG <| Place.cofinite_iff.mpr <| cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballG_some)

variable {K}

end Ade
end OAI.NumberTheory.RankCircuits.LT
