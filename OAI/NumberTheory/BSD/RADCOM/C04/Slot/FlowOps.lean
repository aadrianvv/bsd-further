/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Stable
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Operations on flows
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Arr OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} {X Y : W.C.Radial} {Q : Set Nat.Primes} {B : Box} {A : W.C.Ob}

variable [W.Here]

theorem IsFlow.plus (h : X.IsFlow Q) (k : Y.IsFlow Q) : (X ⊞ Y).IsFlow Q where
  valid := h.valid.plus k.valid
  two := h.two
  rad_self hp u := by rw [rad_plus, h.rad_self hp, k.rad_self hp, id_plus_id, obj_plus]
  rad_comp hp u v w hu hv := by
    simp only [rad_plus]
    rwₒ [plus_comp_plus, h.rad_comp hp hu hv, k.rad_comp hp hu hv]
  rad_comm hp hq _ _ _ _ hu hu' he := by
    simp only [rad_plus]
    rwₒ [plus_comp_plus, plus_comp_plus,
      h.rad_comm hp hq hu hu' he, k.rad_comm hp hq hu hu' he]
  isSharp hp _ _ hu := (h.isSharp hp hu).plus (k.isSharp hp hu)

theorem IsFlow.right (h : X.IsFlow Q) (a : W.Bundle A) : (X.right A).IsFlow Q where
  valid := h.valid.map A.tensorRight
  two := h.two
  rad_self hp u := by rw [rad_right, h.rad_self hp, obj_right, Ob.id_mul]
  rad_comp hp _ _ _ hu hv := by
    simp only [rad_right]
    rwₒ [← comp_mul_id, h.rad_comp hp hu hv]
  rad_comm hp hq _ _ _ _ hu hu' he := by
    simp only [rad_right]
    rwₒ [← comp_mul_id, ← comp_mul_id, h.rad_comm hp hq hu hu' he]
  isSharp hp _ _ hu := let ⟨_,_,s⟩ := h.isSharp hp hu; (s.mul_id a).isSharp

theorem FlowsIn.right (h : X.FlowsIn Q B) (a : W.Bundle A) : (X.right A).FlowsIn Q B where
  toIsFlow := h.toIsFlow.right a
  sharp hp _ _ hu := (h.sharp hp hu).mul_id a

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
