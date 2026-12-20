/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-! Assemble cuts, using a selector. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Selector
open Sheet

variable {C : Sheet} {X Y : C.Ob} {α : Type*}

/-- Assemble by projecting each bundled summand to its sector. -/
def glue [Finite α] (P : Selector X.End α) (U : α → C.Cut) : C.Cut :=
  let := Fintype.ofFinite α
  Finset.univ.sup fun a => (P {a}).arr.map (U a)

theorem glue_eq [Fintype α] (P : Selector X.End α) (U : α → C.Cut) :
    P.glue U = Finset.univ.sup (fun a => (P {a}).arr.map (U a)) := by
  unfold glue
  rw [Subsingleton.elim (Fintype.ofFinite α) (inferInstance : Fintype α)]

theorem sum_event_apply [Fintype α] (P : Selector X.End α) (x : C.El) :
    ∑ b, (P {b}).arr x = X.id x := by
  let eval : X.End →+ C.El :=
    { toFun := fun f => f.arr x
      map_zero' := rfl
      map_add' := fun f g => Arr.add_apply (f.par g) x }
  have h := map_sum eval (fun b => P {b}) Finset.univ
  rw [P.sum_event] at h
  exact h.symm

section
variable [Finite α] (P : Selector X.End α) (U V : α → C.Cut) (a : α)

theorem glue_le_iff (Z : C.Cut) :
    P.glue U ≤ Z ↔ ∀ b, (P {b}).arr.map (U b) ≤ Z := by
  let := Fintype.ofFinite α
  rw [glue_eq, Finset.sup_le_iff]
  simp

theorem glue_le_glue_iff :
    P.glue U ≤ P.glue V ↔ ∀ b, (P {b}).arr.map (U b) ≤ (P {b}).arr.map (V b) := by
  let := Fintype.ofFinite α
  rw [glue_eq, glue_eq]
  exact P.direct.sup_le_iff (fun _ => P.event_map_le ..) (fun _ => P.event_map_le ..)

theorem glue_eq_glue_iff :
    P.glue U = P.glue V ↔ ∀ b, (P {b}).arr.map (U b) = (P {b}).arr.map (V b) := by
  simp only [le_antisymm_iff, glue_le_glue_iff, forall_and]

variable {Z Z' : C.Cut}

variable {P} in
theorem Stable.glue_const (h : P.Stable Z) : P.glue (fun _ : α => Z) = Z := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  simp_rw [h.map_eq]
  exact h.recompose

variable {U V}

variable {P} {Q : Selector Y.End α} {f : C.Arr}

end

end OAI.NumberTheory.BSD.RADCOM.Selector
