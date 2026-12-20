/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-! Further definitions for tensor statements. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} [C.Tensor]

/-- Union (join) of the cylinders on two cuts. For cuts on the displayed objects. -/
def cross [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

variable [C.Tag]

/-- Products of objects tagged in the set; also allows zero if it is central.

We specify the latter for zero rather than including all central objects
for better preservation by functors.
-/
inductive Colors : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : (0 : C.Ob).Central) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X*Y) s

@[simp] theorem colors_one (s : Set ℝ) : Colors (1 : C.Ob) s := .one s

@[simp] theorem colors_zero [C.Ab] [C.StrictZero] (s : Set ℝ) : Colors (0 : C.Ob) s :=
  .of_zero central_zero s

@[simp] theorem colors_tag (X : C.Ob) (r : ℝ) : (X.tag r).Colors {r} :=
  .tag _ (Set.mem_singleton _)

variable {X Y : C.Ob} {s t : Set ℝ}

theorem Colors.mono (p : X.Colors s) (h : s ⊆ t) : X.Colors t := by
  induction p with
  | tag X hr => exact .tag _ (h hr)
  | one => exact .one _
  | of_zero e => exact .of_zero e _
  | mul _ _ ihx ihy => exact .mul (ihx h) (ihy h)

theorem Colors.mul_union (p : X.Colors s) (q : Y.Colors t) :
    (X*Y).Colors (s ∪ t) :=
  .mul (p.mono Set.subset_union_left) (q.mono Set.subset_union_right)

theorem Colors.apart_tag (p : X.Colors s) (Y : C.Ob) {r : ℝ} (hr : r ∉ s) :
    X.Apart (Y.tag r) := by
  induction p with
  | tag X hr' => exact tag_apart X Y fun h => hr (h ▸ hr')
  | one => exact one_apart _
  | of_zero e => exact e _
  | mul _ _ ihx ihy => exact (ihx hr).mul_left (ihy hr)

theorem Colors.apart (p : X.Colors s) (q : Y.Colors t) (h : Disjoint s t) :
    X.Apart Y := by
  induction q with
  | tag Y hr => exact p.apart_tag Y (fun hr' => Set.disjoint_left.mp h hr' hr)
  | one => exact apart_one _
  | of_zero e => exact (e X).symm
  | mul _ _ ihx ihy => exact (ihx h).mul_right (ihy h)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
