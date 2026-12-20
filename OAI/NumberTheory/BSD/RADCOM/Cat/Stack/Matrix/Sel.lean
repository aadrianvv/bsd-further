/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-! Basic API for selecting coordinates. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

open Arr

variable {C : Sheet} (W : C.Ob) {ι κ η : Type*} [Finite ι] [Finite κ] [Finite η]
variable (f : ι → κ) (g : κ → η)

@[simp] theorem pr_sel (i : ι) :
    (W.colsStack ι).pr i ⊚ W.sel f = (W.colsStack κ).pr (f i) :=
  (W.colsStack ι).pr_lift (f := fun i => (W.colsStack κ).pr (f i))
    (fun i => (W.colsStack κ).pr_on (f i)) i

@[simp] theorem scatter_inc (i : ι) :
    W.scatter f ⊚ (W.colsStack ι).inc i = (W.colsStack κ).inc (f i) :=
  (W.colsStack ι).desc_inc (f := fun i => (W.colsStack κ).inc (f i))
    (fun i => (W.colsStack κ).inc_on (f i)) i

@[simp] theorem pr_sel_apply (i : ι) (x : C.El) :
    (W.colsStack ι).pr i (W.sel f x) = (W.colsStack κ).pr (f i) x :=
  congr_apply (W.pr_sel f i) x

theorem pr_sel_assoc (i : ι) (a : C.Arr) :
    (W.colsStack ι).pr i ⊚ W.sel f ⊚ a = (W.colsStack κ).pr (f i) ⊚ a := by
  rw [← comp_assoc, pr_sel]

@[simp] theorem sel_pack (x : κ → C.El) :
    W.sel f ((W.colsStack κ).pack x) = (W.colsStack ι).pack (fun i => x (f i)) := by
  refine (W.colsStack ι).el_ext ((W.sel_on f).apply_mem _) ((W.colsStack ι).pack_mem _)
    (fun i => ?_)
  simp

theorem sel_lift (X : C.Ob) (a : κ → C.Arr) :
    W.sel f ⊚ (W.colsStack κ).lift X a = (W.colsStack ι).lift X (fun i => a (f i)) := by
  refine (W.colsStack ι).pr_ext ((W.sel_on f).comp ((W.colsStack κ).lift_on X a))
    ((W.colsStack ι).lift_on X _) (fun i => ?_)
  rw [pr_sel_assoc, Stack.pr_lift', Stack.pr_lift']
  rfl

theorem sel_diag (X : C.Ob) (a : κ → C.Arr) :
    W.sel f ⊚ (X.colsStack κ).diag (W.colsStack κ) a
    = (X.colsStack ι).diag (W.colsStack ι) (fun i => a (f i)) ⊚ X.sel f := by
  rw [Stack.diag_eq_lift, sel_lift, Stack.diag_eq_lift]
  simp only [colsStack_total]
  rw [Stack.lift_comp _ (X.sel_on f)]
  simp only [comp_assoc, pr_sel]

theorem sel_colsMap (X : C.Ob) (a : C.Arr) :
    W.sel f ⊚ X.colsMap W κ a = X.colsMap W ι a ⊚ X.sel f :=
  W.sel_diag f X (fun _ => a)

variable {α : Type*} {S T R : Finset α}

theorem mem_ker_sel (x : C.El) :
    x ∈ (W.sel f).ker ↔
      x ∈ (W.cols κ).full ∧ ∀ i, (W.colsStack κ).pr (f i) x = 0 := by
  rw [mem_ker]
  refine and_congr_right (fun _ => ⟨fun h i => ?_, fun h => ?_⟩)
  · rw [← W.pr_sel_apply f, h, map_zero]
  · refine (W.colsStack ι).el_ext ((W.sel_on f).apply_mem x) (Cut.zero_mem _) (fun i => ?_)
    rw [pr_sel_apply, map_zero]
    exact h i

theorem mem_ker_colsRes (h : S ⊆ T) (x : C.El) :
    x ∈ (W.colsRes h).ker ↔
      x ∈ (W.cols T).full ∧ ∀ i : T, i.val ∈ S → (W.colsStack T).pr i x = 0 := by
  rw [mem_ker_sel]
  exact and_congr_right fun _ =>
    ⟨fun hh i hi => hh ⟨i,hi⟩, fun hh i => hh _ i.property⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
