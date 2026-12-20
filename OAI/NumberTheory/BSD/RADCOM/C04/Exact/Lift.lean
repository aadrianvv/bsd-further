/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-! # Lifting through a trimming -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]

theorem exists_table [F.Full] {N : Net} {Y : D.Table N} (hy : Y.Valid)
    (x : N.V → C.Ob) (hx : ∀ i, F.ob (x i) = Y.obj i) :
    ∃ X : C.Table N, X.Valid ∧ X.obj = x ∧ F.table X = Y := by
  have ht (e : N.E) : Y.arr e :ₒ F.ob (x (N.src e)) ⟶ F.ob (x (N.tgt e)) := by
    rw [hx, hx]; exact hy e
  choose f t a using fun e => F.arr_surj (by wt) (by wt) (ht e)
  exact ⟨⟨x, f⟩, t, rfl, Table.ext (funext hx) (funext a)⟩

theorem isEquiv_of_surjective [D.Reg] [F.PP] [F.Full] [F.Reflects]
    (surj : Function.Surjective F.ob) : F.IsEquiv where
  ess_surj Y := by
    obtain ⟨X, rfl⟩ := surj Y
    exact ⟨F.link X, by wt⟩
  cut_surj X d V v := by
    obtain ⟨A, hA⟩ := surj ((F.ob X).sub V)
    have hi : (F.ob X).incl V :ₒ F.ob A ⟶ F.ob X := by wt
    obtain ⟨i, ti, ei⟩ := F.arr_surj (by wt) d hi
    exact ⟨i.im, by wt, by rwₒ [cut_im, ei, Ob.im_incl]⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet
variable [RFTransport] {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.Here] (P : GoodSet) [W.RRegular P] [V.RRegular P]

theorem exists_rf [F.c.Full] (Y : (V.R P).Ob)
    (x : SlotV → W.C.Ob) (hx : ∀ i, F.c.ob (x i) = (V.vertex P i).ob Y) :
    ∃ X, (∀ i, (W.vertex P i).ob X = x i) ∧ (F.rf P).ob X = Y := by
  obtain ⟨T, ht, e, f⟩ := F.c.exists_table ((V.rack P).valid Y) x hx
  obtain ⟨X, rfl⟩ := (W.rack P).exists_ob (RFTransport.reflect F ht (by rw [f]; exact V.isRF Y))
  exact ⟨X, congrFun e, (V.rack P).table_injective ((F.rf_rf P X).trans f)⟩

variable [F.c.Full]

instance [F.c.Faithful] : (F.rf P).Full := by unfold rf; infer_instance

theorem rf_surjective
    (hs : ∀ B, V.Bundle B → ∃ A, F.c.ob A = B) :
    Function.Surjective (F.rf P).ob := by
  intro Y
  choose x hx using fun i => hs _ (V.bundle_vertex i Y)
  obtain ⟨X, _, e⟩ := F.exists_rf P Y x hx
  exact ⟨X, e⟩

theorem rf_equiv [F.c.Faithful]
    (hs : ∀ B, V.Bundle B → ∃ A, F.c.ob A = B) :
    (F.rf P).IsEquiv :=
  (F.rf P).isEquiv_of_surjective (F.rf_surjective P hs)

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
