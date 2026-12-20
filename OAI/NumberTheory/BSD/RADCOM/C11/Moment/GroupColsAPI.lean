/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.GroupCols
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Bundle
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColHom
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.BundleAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.BundleMk

/-!
# Compatibility of grouped columns

Chart, grading, limit, endomorphisms.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

namespace Chart.Columns

variable {C : Sheet} {W : C.Ob} {c : Chart W.columnShell ℝ}
variable {ι : Type} [Finite ι]

theorem stable_groupCols (h : c.Columns) (hc : c.Law) (J : ι → Type) [∀ i, Finite (J i)] :
    c.Stable (W.groupCols J) (fun i => W.colsCol (J i)) (W.colsCol (Sigma J)) where
  ok := (h.stable _).ok
  total := rfl
  inc i := by
    rw [Ob.groupCols_inc]
    exact (h.stable (W.colsCol (J i))).integral_desc hc (h.stable _).ok
      (fun j => (h.stable (W.colsCol (Sigma J))).inc ⟨i,j⟩)
  pr i := by
    rw [Ob.groupCols_pr]
    exact (h.stable (W.colsCol (J i))).integral_lift hc (h.stable _).ok
      (fun j => (h.stable (W.colsCol (Sigma J))).pr ⟨i,j⟩)

end Chart.Columns

namespace Sheet

variable {ι : Type*} [Finite ι]
variable (J : ι → Type*) [∀ i, Finite (J i)]

namespace Ob.Hom

variable {C : Sheet} {V W : C.Ob}

theorem cols_sigma (f : V.Hom W) :
    (f.cols (Sigma J)).arr =
      (V.groupCols J).diag (W.groupCols J) (fun i => (f.cols (J i)).arr) := by
  rw [arr_cols, colsMap, ← V.sigma_groupCols, ← W.sigma_groupCols, Stack.sigma_diag]
  rfl

theorem map_cols_sigma (f : V.Hom W) (U : ι → C.Cut) :
    (f.cols (Sigma J)).arr.map ((V.groupCols J).box U) =
      (W.groupCols J).box (fun i => (f.cols (J i)).arr.map (U i)) := by
  rw [cols_sigma]
  exact Stack.map_diag_box _ _ (fun _ => on _) _

end Ob.Hom
end Sheet
end OAI.NumberTheory.BSD.RADCOM
