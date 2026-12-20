/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Linearity and grading
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ}
    {K : Type*} [Field K] [C.Linear K]

namespace Sheet.Fil

theorem Valid.over_sca (hf : f.Valid) (k : K) :
    f.Over f (f.base.sca k) (f.gr.sca k) := by
  refine hf.over_of_inc hf (Ob.sca_on ..) (Ob.sca_on ..)
    (k := fun i => (f.stack.part i).sca k) (fun i => ?_) (fun i => ?_)
  · rw [← hf.obj, ← hf.host i]
    have h := hf.cell i
    refine ⟨h, h, Ob.sca_on .., Ob.sca_on ..,
      (f.cell i).mid.sca k, Ob.sca_on .., ?_, ?_⟩
    · rw [Arr.sca_comp k h.i.tgt, Arr.comp_sca k h.i.src]
    · rw [Arr.sca_comp k h.p.tgt, Arr.comp_sca k h.p.src]
  · rw [Arr.sca_comp k (f.stack.inc_on i).tgt, Arr.comp_sca k (f.stack.inc_on i).src]

namespace Valid
variable (hf : f.Valid) {ι κ : Type*} [Finite ι] [Finite κ]
include hf

theorem over_mtrx (M : Matrix κ ι K) :
    (f.cols ι).Over (f.cols κ) (f.base.mtrx M) (f.gr.mtrx M) :=
  (hf.cols_spec ι).toBundle.over_mat (hf.cols_spec κ).toBundle
    (fun j i => hf.over_sca (M j i))

end Valid
end Sheet.Fil

end OAI.NumberTheory.BSD.RADCOM
