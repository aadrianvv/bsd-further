/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal

/-! Transport of columns across links and strict maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


namespace Map
variable {D : Sheet} {X Y : C.Ob} {f : C.Arr}

namespace Link
variable {F : C.Map D} (l m : F.Link) (ι : Type*) [Finite ι]

def cols : F.Link := sum (fun _ : ι => l)

@[simp, wt] theorem src_cols : (l.cols ι).src = l.src.cols ι := rfl
@[simp, wt] theorem tgt_cols : (l.cols ι).tgt = l.tgt.cols ι := rfl

end Link

variable (F : C.Map D) (ι : Type*) [Finite ι]

variable [F.StrictAdd]

theorem send_colsStack (d : F.Dom X) :
    (X.colsStack ι).send F (fun _ => d) = (F.ob X).colsStack ι :=
  F.send_stack _ _

theorem map_colsStack [F.Total] (X : C.Ob) :
    (X.colsStack ι).map F = (F.ob X).colsStack ι :=
  F.map_stack _

@[wt] theorem ob_cols (d : F.Dom X) : F.ob (X.cols ι) = (F.ob X).cols ι :=
  congrArg Stack.total (F.send_colsStack ι d)

variable [F.Total]

theorem ob_colsT (X : C.Ob) : F.ob (X.cols ι) = (F.ob X).cols ι :=
  F.ob_cols ι (F.dom_all X)

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
