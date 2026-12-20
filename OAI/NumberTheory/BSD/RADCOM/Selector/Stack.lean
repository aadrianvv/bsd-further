/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Selector.Glue
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Stack

/-!
Selectors and stacks.

* `s.diagSelector P`: direct sum of selectors.
* `s.selector`: selector by parts; `s.selector.Stable Z` iff Z is a box.
* `P.stack`: split a finite selector in a regular sheet.
* `P.cols ι`: column amplification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr
open scoped Classical

variable {C : Sheet} {X Y : C.Ob} {α β ι : Type*} [Finite ι]

namespace Selector

variable (R : Type*) [Ring R] (a : α)

variable (X) in
theorem cut_atPoint (e : Set α) [Decidable (a ∈ e)] :
    (atPoint X.End a).cut e = if a ∈ e then X.full else ⊥ := by
  by_cases h : a ∈ e <;> simp [cut,atPoint_event,h]

theorem stable_atPoint {Z : C.Cut} (hz : Z ≤ X.full) :
    (atPoint X.End a).Stable Z :=
  (atPoint X.End a).stable_of_le_singleton (a := a) (by simpa [cut_atPoint])

theorem intertwines_atPoint {f : C.Arr} (hf : f :ₒ X ⟶ Y) :
    (atPoint X.End a).Intertwines (atPoint Y.End a) f where

  on := hf
  comm e := by
    obtain ⟨rfl,rfl⟩ := hf
    by_cases h : a ∈ e <;> simp [atPoint_event,h]

end Selector

namespace Sheet.Stack

variable (s t : C.Stack ι)

section Diag

variable (P : ∀ i, Selector (s.part i).End α)

theorem arr_diagSelector (e) :
    (s.diagSelector P e).arr = s.diag s (fun i => (P i e).arr) := rfl

theorem cut_diagSelector (e) :
    (s.diagSelector P).cut e = s.box (fun i => (P i).cut e) :=
  s.im_diag s (fun i => (P i e).on)

theorem intertwines_inc (i) : (P i).Intertwines (s.diagSelector P) (s.inc i) where
  on := s.inc_on i
  comm e := (s.diag_inc s (fun i => (P i e).on) i).symm

theorem stable_diagSelector_box {U : ι → C.Cut} (h : ∀ i, (P i).Stable (U i)) :
    (s.diagSelector P).Stable (s.box U) where
  le_full := s.box_le_full _
  map_le e := by
    rw [arr_diagSelector, s.map_diag_box s (fun i => (P i e).on)]
    exact s.box_mono (fun i => (h i).map_le _)

variable {P} {Q : ∀ i, Selector (t.part i).End α} {R : Selector X.End α}

theorem intertwines_diag {f : ι → C.Arr}
    (h : ∀ i, (P i).Intertwines (Q i) (f i)) :
    (s.diagSelector P).Intertwines (t.diagSelector Q) (s.diag t f) := by
  refine (Selector.intertwines_iff _ _ (s.diag_on t f)).mpr (fun e => ?_)
  rw [cut_diagSelector, cut_diagSelector, s.map_diag_box t (fun i => (h i).on)]
  exact t.box_mono (fun i => (h i).map_cut_le _)

end Diag

section Selector

theorem arr_selector (e : Set ι) [DecidablePred (· ∈ e)] :
    (s.selector e).arr = s.diag s (fun i =>
      if i ∈ e then (s.part i).id else (s.part i).zero (s.part i)) := by
  rw [selector,arr_diagSelector]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i ∈ e <;> simp [Selector.atPoint_event,h]

theorem cut_selector (e : Set ι) [DecidablePred (· ∈ e)] :
    s.selector.cut e = s.box (fun i => if i ∈ e then (s.part i).full else ⊥) := by
  rw [selector,cut_diagSelector]
  exact congrArg _ (funext fun i => Selector.cut_atPoint _ i e)

theorem intertwines_inc_selector (i) :
    (Selector.atPoint (s.part i).End i).Intertwines s.selector (s.inc i) :=
  s.intertwines_inc (fun i => .atPoint _ i) i

theorem selector_inc (i) (e : Set ι) [Decidable (i ∈ e)] :
    (s.selector e).arr ⊚ s.inc i =
      if i ∈ e then s.inc i else (s.part i).zero s.total := by
  rw [← (s.intertwines_inc_selector i).comm, Selector.atPoint_event]
  split
  · exact comp_id (s.src_inc i)
  · simp

theorem arr_selector_singleton (i) :
    (s.selector {i}).arr = s.inc i ⊚ s.pr i := by
  refine s.inc_ext (Ob.Hom.on _) ((s.inc_on i).comp (s.pr_on i)) (fun j => ?_)
  rw [selector_inc, comp_assoc]
  by_cases h : i = j
  · subst j; rw [pr_inc, comp_id (s.src_inc i), ite_eq_left (Set.mem_singleton i)]
  · rw [pr_inc_ne _ h]; simp [Ne.symm h]

theorem cut_selector_singleton (i) : s.selector.cut {i} = (s.inc i).im := by
  rw [Selector.cut, arr_selector_singleton, im_comp, (s.epi_pr i).im, tgt_pr,
      map_full (s.src_inc i)]

theorem glue_selector (U : ι → C.Cut) :
    s.selector.glue U = s.box (fun i => (s.pr i).map (U i)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [Selector.glue_le_iff, box_le_iff]
    simp only [arr_selector_singleton, map_comp]

theorem stable_selector_box (U : ι → C.Cut) : s.selector.Stable (s.box U) := by
  rw [← box_inf_full, selector]
  exact s.stable_diagSelector_box _ (fun i => Selector.stable_atPoint i inf_le_right)

theorem intertwines_diag_selector {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    s.selector.Intertwines t.selector (s.diag t f) :=
  s.intertwines_diag t (P := fun i => .atPoint _ i) (Q := fun i => .atPoint _ i)
    (fun i => Selector.intertwines_atPoint i (hf i))

theorem diag_of_intertwines {f : C.Arr} (h : s.selector.Intertwines t.selector f) :
    s.diag t (fun i => t.pr i ⊚ f ⊚ s.inc i) = f := by
  refine s.inc_ext (s.diag_on ..) h.on (fun i => ?_)
  rw [diag_inc, ← comp_assoc, ← t.arr_selector_singleton, ← comp_assoc, ← h.comm,
      comp_assoc, selector_inc, ite_eq_left (Set.mem_singleton i)]
  exact fun j => (t.pr_on j).comp (h.on.comp (s.inc_on j))

end Selector

end Sheet.Stack

namespace Selector

section Split

theorem ext_cut_finite [Finite α] {P Q : Selector X.End α}
    (h : ∀ i, P.cut {i} ≤ Q.cut {i}) : P = Q := by
  apply ext_cut
  intro e
  rw [← e.toFinite.coe_toFinset, P.cut_finset, Q.cut_finset]
  exact Finset.sup_mono_fun (fun i _ => h i)

variable [C.Reg] (P : Selector X.End ι)

/-- Split the selector into a stack by taking subobjects. -/
def stack : C.Stack ι :=
  let := Fintype.ofFinite ι
  P.direct.stack

@[simp] theorem stack_total : P.stack.total = X := rfl
@[simp] theorem stack_part (i) : P.stack.part i = X.sub (P.cut {i}) := rfl

theorem stack_inc (i) : P.stack.inc i = X.incl (P.cut {i}) := by
  let := Fintype.ofFinite ι
  exact P.direct.stack_inc _

@[simp] theorem stack_inc_im (i) : (P.stack.inc i).im = P.cut {i} := by
  let := Fintype.ofFinite ι
  exact P.direct.stack_inc_im _

theorem selector_stack : P.stack.selector = P :=
  ext_cut_finite fun i => by rw [Stack.cut_selector_singleton, stack_inc_im]

theorem stack_inc_pr (i) : P.stack.inc i ⊚ P.stack.pr i = (P {i}).arr := by
  rw [← Stack.arr_selector_singleton]
  exact congrArg (fun p : Selector X.End ι => (p {i}).arr) P.selector_stack

theorem glue_eq_box (U : ι → C.Cut) :
    P.glue U = P.stack.box (fun i => (P.stack.pr i).map (U i)) :=
  (congrArg (fun p : Selector X.End ι => p.glue U) P.selector_stack.symm).trans
    (P.stack.glue_selector U)

end Split

variable (P : Selector X.End α) (ι)

theorem cols_event (e) : P.cols ι e = (P e).cols ι := rfl

theorem cut_cols (e) :
    (P.cols ι).cut e = (X.colsStack ι).box (fun _ => P.cut e) :=
  (X.colsStack ι).cut_diagSelector (fun _ => P) e

variable {κ : Type*} [Finite κ] {ι}

variable {K : Type*} [Field K] [C.Linear K]

variable {P} (ι)

end Selector
end OAI.NumberTheory.BSD.RADCOM
