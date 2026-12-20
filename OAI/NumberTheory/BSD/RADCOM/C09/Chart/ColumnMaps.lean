/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Integral scalars and arrows between columns

In a lawful chart, the scalars acting integrally on a given frame form
a subfield. In a column chart they act integrally on every column if so on
the single-column frame.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {C : Sheet} {K : Type*} [Field K] [C.Linear K]

namespace Columns
variable {W : C.Ob} {d : Chart W.columnShell ℝ} (hc : d.Columns)
include hc

theorem stable (a : W.Col) : d.Stable a.stack (fun _ => W.oneCol) a :=
  ⟨trivial, rfl, hc.inc a, hc.pr a⟩

variable (hd : d.Law)
include hd

theorem isom_compare (a b : W.Col) {ι : Type*} [Finite ι]
    (e : ι ≃ a.I) (e' : ι ≃ b.I) :
    d.Isom a b ((a.stack.reindex e).compare (b.stack.reindex e')) :=
  ((hc.stable a).reindex e).isom_compare hd ((hc.stable b).reindex e')

theorem integral_mat (a b : W.Col) {f : b.I → a.I → C.Arr}
    (h : ∀ j i, d.Integral W.oneCol W.oneCol (f j i)) :
    d.Integral a b (a.stack.mat b.stack f) :=
  (hc.stable a).integral_mat hd (hc.stable b) h

theorem integral_colsMap (ι : Type) [Finite ι] {x : C.Arr}
    (h : d.Integral W.oneCol W.oneCol x) :
    d.Integral (W.colsCol ι) (W.colsCol ι) (W.colsMap W ι x) :=
  (hc.stable (W.colsCol ι)).integral_diag hd (hc.stable (W.colsCol ι)) fun _ => h

variable {ι κ : Type} [Finite ι] [Finite κ]
    (h : ∀ k : K, d.Integral W.oneCol W.oneCol (W.sca k))
include h

theorem integral_mtrx (M : Matrix κ ι K) :
    d.Integral (W.colsCol ι) (W.colsCol κ) (W.mtrx M) :=
  hc.integral_mat hd (W.colsCol ι) (W.colsCol κ) (fun _ _ => h _)

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart
