/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Transport of structural arrows for biproducts and distributivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob
variable {C D : Sheet} {F : C.Map D} {X Y Z : C.Ob}

namespace Link

variable [C.Tensor] [D.Tensor] [F.Sym]

end Link

variable (F) [F.StrictAdd]

theorem arr_plusSwap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.plusSwap Y) = (F.ob X).plusSwap (F.ob Y) := by
  rwₒ [plusSwap, arr_pair, arr_snd, arr_fst, plusSwap]

theorem arr_plusAssoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusAssoc Y Z) = (F.ob X).plusAssoc (F.ob Y) (F.ob Z) := by
  rwₒ [plusAssoc, arr_pair, arr_pair, arr_comp, arr_comp, arr_fst, arr_fst,
    arr_snd, arr_snd, ob_plus, plusAssoc]

variable [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul]

theorem arr_plusMul (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusMul Y Z) = (F.ob X).plusMul (F.ob Y) (F.ob Z) := by
  rwₒ [plusMul, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, plusMul]

theorem arr_mulPlus (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.mulPlus Y Z) = (F.ob X).mulPlus (F.ob Y) (F.ob Z) := by
  rwₒ [mulPlus, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, mulPlus]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
