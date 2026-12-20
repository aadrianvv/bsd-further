/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsWt
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-! The diagonal action on columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


variable {X Y : C.Ob} {f g : C.Arr}

namespace Ob

section
variable (X Y) (ι : Type*) [Finite ι]

@[simp] theorem colsMap_id : X.colsMap X ι X.id = (X.cols ι).id :=
  (X.colsStack ι).diag_id

end

variable (ι : Type*) [Finite ι]

theorem colsMap_eq (h : f :ₒ X ⟶ Y) : X.colsMap Y ι f = f.cols ι := by
  rw [← h.src, ← h.tgt]; rfl

theorem colsMap_comp (h : f :ₒ X ⟶ Y) (Z : C.Ob) (g : C.Arr) :
    X.colsMap Z ι (g ⊚ f) = Y.colsMap Z ι g ⊚ X.colsMap Y ι f :=
  ((X.colsStack ι).diag_comp_diag (Y.colsStack ι) (Z.colsStack ι)
    (f := fun _ => f) (fun _ => h) (fun _ => g)).symm

end Ob

namespace Arr
variable (ι : Type*) [Finite ι]

theorem On.cols (h : f :ₒ X ⟶ Y) : f.cols ι :ₒ X.cols ι ⟶ Y.cols ι := by
  simp [h.src,h.tgt]

theorem cols_eq (h : f :ₒ X ⟶ Y) : f.cols ι = X.colsMap Y ι f :=
  (Ob.colsMap_eq ι h).symm

@[simp] theorem cols_id (X : C.Ob) : X.id.cols ι = (X.cols ι).id :=
  X.colsMap_id ι

theorem cols_comp (h : f.tgt = g.src) :
    (g ⊚ f).cols ι = g.cols ι ⊚ f.cols ι := by
  simpa only [cols,src_comp,tgt_comp,← h] using
    (Ob.colsMap_comp ι (show f :ₒ f.src ⟶ f.tgt from ⟨rfl,rfl⟩) g.tgt g)

@[wt] theorem Mono.cols (h : f.Mono) : (f.cols ι).Mono :=
  (f.src.colsStack ι).mono_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

@[wt] theorem Epi.cols (h : f.Epi) : (f.cols ι).Epi :=
  (f.src.colsStack ι).epi_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

@[wt] theorem Iso.cols (h : f.Iso) : (f.cols ι).Iso :=
  (f.src.colsStack ι).iso_diag (f.tgt.colsStack ι) (f := fun _ => f)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => h)

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
