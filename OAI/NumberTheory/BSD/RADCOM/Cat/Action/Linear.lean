/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-! # Linearity of actions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action
open Ob Arr

variable {K : Type*} [Field K]
    {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]
    [R.Linear K] [N.Linear K] [N.Compatible K]

omit [N.Ab] in
private theorem tensor_left (X Y : N.Ob) (r : K) :
    (X*Y).sca r = X.id * Y.sca r := by
  apply (mono_swap X Y).cancel (by simp) (by simp)
  rw [swap_nat_of_tgt, ← Compatible.tensor, src_sca, src_id, comp_sca, sca_comp] <;> simp

variable (a : R.Action N) [a.forget.Linear K]

omit [N.Compatible K] in
private theorem forget_sca (X : R.Ob) (r : K) :
    a.forget.arr (X.sca r) = (a.forget.ob X).sca r :=
  Map.Linear.sca X (by wt) r

theorem sca_star_id (X : R.Ob) (Y : N.Ob) (r : K) :
    X.sca r ⋆[a] Y.id = (X ⋆[a] Y).sca r := by
  apply a.ext_arr (by constructor <;> simp)
  rw [arr_star, forget_sca, forget_sca, ob_star, Compatible.tensor]

theorem id_star_sca (X : R.Ob) (Y : N.Ob) (r : K) :
    X.id ⋆[a] Y.sca r = (X ⋆[a] Y).sca r := by
  apply a.ext_arr (by constructor <;> simp)
  rwₒ [arr_star, Map.arr_id, forget_sca, ob_star, tensor_left]

instance (X) : (a.left X).Linear K := ⟨fun Y _ r => a.id_star_sca X Y r⟩
instance (Y) : (a.right Y).Linear K := ⟨fun X _ r => a.sca_star_id X Y r⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action
