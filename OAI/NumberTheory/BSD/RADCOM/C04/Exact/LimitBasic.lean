/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Limit
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareBasic

/-!
# Basic coherence of R links
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Coh Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable {L : Limit U (fun _ => W) V}
variable {P : GoodSet} [W.RRegular P] [V.RRegular P] [L.RFRegular P]

variable {l m : (L.rf P).UPLink}

theorem arr_of_gv {f g}
    (hs : ∀ᶠ i in U, f i :ₒ l.src i ⟶ m.src i)
    (ht : g :ₒ l.tgt ⟶ m.tgt)
    {j : SlotV} (hj : 0 < j.scale)
    (h : (l.vertex j).g.Arr (m.vertex j).g
      (fun i => (W.gv P j).arr (f i)) ((V.gv P j).arr g)) :
    l.Arr m f g := by
  have := V.reflects_gv P hj
  exact (L.rfSquare P j).reflect_arr hs ht h

variable (l m)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
