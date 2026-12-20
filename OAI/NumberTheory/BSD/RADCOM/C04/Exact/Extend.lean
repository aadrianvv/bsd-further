/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Extend
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Recognizing arrows of the restriction category
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Filter Sheet

variable (W : Coh) [W.Here] {P : GoodSet} [W.RRegular P]
    {X Y : (W.R P).Ob}

theorem genericExtendR {m : SlotV → W.G.Arr}
    (h : (W.η.table (W.rf X)).IsHom (W.η.table (W.rf Y)) m)
    (hint : ∀ w, W.Integral ((W.rf X).T w) ((W.rf Y).T w) (m (.tape w))) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ ∀ i, (W.gv P i).arr f = m i := by
  have ok := (W.isRF X).integral (W.isRF Y).toSharpRF h hint
  obtain ⟨f,hf,e⟩ := (W.rack P).exists_arr
    (h.integral_lift (W.isRF X).valid (W.isRF Y).valid ok)
  exact ⟨f,hf,fun i ↦ (congrArg W.η.arr (congrFun e i)).trans (ok i).eta_lift⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
