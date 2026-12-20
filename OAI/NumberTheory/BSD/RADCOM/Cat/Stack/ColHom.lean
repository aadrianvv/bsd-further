/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic

/-! Typed Hom helpers for columns and operator matrices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Hom
variable {C : Sheet} {ι κ : Type*} [Finite ι] [Finite κ] {X Y Z : C.Ob}

def cinc (X : C.Ob) (i : ι) : X.Hom (X.cols ι) :=
  ⟨_, (X.colsStack ι).inc_on i⟩

def cproj (X : C.Ob) (i : ι) : (X.cols ι).Hom X :=
  ⟨_, (X.colsStack ι).pr_on i⟩

def Hom.clift (f : ι → X.Hom Y) : X.Hom (Y.cols ι) :=
  ⟨(Y.colsStack ι).lift X (fun i ↦ (f i).arr), ⟨rfl, rfl⟩⟩

def Hom.cdesc (f : ι → X.Hom Y) : (X.cols ι).Hom Y :=
  ⟨(X.colsStack ι).desc Y (fun i ↦ (f i).arr), ⟨rfl, rfl⟩⟩

def opM (X : C.Ob) (M : Matrix ι κ X.End) : (X.cols κ).Hom (X.cols ι) :=
  ⟨_, X.opMat_on M⟩

@[simp] theorem arr_cinc (X : C.Ob) (i : ι) : (X.cinc i).arr = (X.colsStack ι).inc i := rfl
@[simp] theorem arr_cproj (X : C.Ob) (i : ι) : (X.cproj i).arr = (X.colsStack ι).pr i := rfl

@[simp] theorem Hom.arr_clift (f : ι → X.Hom Y) :
    (clift f).arr = (Y.colsStack ι).lift X (fun i ↦ (f i).arr) := rfl

@[simp] theorem Hom.arr_cdesc (f : ι → X.Hom Y) :
    (cdesc f).arr = (X.colsStack ι).desc Y (fun i ↦ (f i).arr) := rfl

@[simp] theorem arr_opM (X : C.Ob) (M : Matrix ι κ X.End) :
    (X.opM M).arr = X.opMat M := rfl

@[simp] theorem cproj_cinc_same (X : C.Ob) (i : ι) :
    X.cproj i ⊚ₜ X.cinc i = 1 :=
  Hom.ext ((X.colsStack ι).pr_inc i)

theorem cproj_ext {a b : X.Hom (Y.cols ι)}
    (h : ∀ i, Y.cproj i ⊚ₜ a = Y.cproj i ⊚ₜ b) : a = b :=
  Hom.ext ((Y.colsStack ι).pr_ext a.on b.on fun i ↦ congrArg arr (h i))

theorem cinc_ext {a b : (X.cols ι).Hom Y}
    (h : ∀ i, a ⊚ₜ X.cinc i = b ⊚ₜ X.cinc i) : a = b :=
  Hom.ext ((X.colsStack ι).inc_ext a.on b.on fun i ↦ congrArg arr (h i))

@[simp] theorem cproj_clift (f : ι → X.Hom Y) (i : ι) :
    Y.cproj i ⊚ₜ clift f = f i :=
  Hom.ext ((Y.colsStack ι).pr_lift (fun j ↦ (f j).on) i)

@[simp] theorem cdesc_cinc (f : ι → X.Hom Y) (i : ι) :
    cdesc f ⊚ₜ X.cinc i = f i :=
  Hom.ext ((X.colsStack ι).desc_inc (fun j ↦ (f j).on) i)

theorem Hom.comp_cdesc (a : Y.Hom Z) (f : ι → X.Hom Y) :
    a ⊚ₜ cdesc f = cdesc (fun i ↦ a ⊚ₜ f i) := by
  apply cinc_ext; intro i
  rw [comp_assoc, cdesc_cinc, cdesc_cinc]

section
variable {j : Type*} [Fintype j]

theorem sum_cinc_cproj (X : C.Ob) (j : Type*) [Fintype j] :
    (∑ i : j, X.cinc i ⊚ₜ X.cproj i) = 1 := by
  apply Hom.ext
  rw [arr_sumAll]
  exact (X.colsStack j).sum_inc_pr

theorem Hom.comp_via_cols (g : (Y.cols j).Hom Z) (f : X.Hom (Y.cols j)) :
    g ⊚ₜ f = ∑ i, (g ⊚ₜ Y.cinc i) ⊚ₜ Y.cproj i ⊚ₜ f := by
  calc
    _ = g ⊚ₜ (∑ i : j, Y.cinc i ⊚ₜ Y.cproj i) ⊚ₜ f := by rw [sum_cinc_cproj, one_comp]
    _ = _ := by simp only [finset_sum_comp, comp_finset_sum, comp_assoc]

theorem Hom.cdesc_comp (g : j → Y.Hom Z) (f : X.Hom (Y.cols j)) :
    cdesc g ⊚ₜ f = ∑ i, g i ⊚ₜ Y.cproj i ⊚ₜ f := by
  rw [comp_via_cols]
  simp only [cdesc_cinc]

theorem Hom.cdesc_clift (g : j → Y.Hom Z) (f : j → X.Hom Y) :
    cdesc g ⊚ₜ clift f = ∑ i, g i ⊚ₜ f i := by
  rw [cdesc_comp]
  simp only [cproj_clift]

end

theorem opM_mul (X : C.Ob) {j : Type*} [Fintype j]
    (M : Matrix ι j X.End) (N : Matrix j κ X.End) :
    X.opM (M * N) = X.opM M ⊚ₜ X.opM N :=
  Hom.ext (X.opMat_mul M N)

@[simp] theorem opM_one (X : C.Ob) [DecidableEq ι] :
    X.opM (1 : Matrix ι ι X.End) = 1 :=
  Hom.ext X.opMat_one

theorem cproj_opM (X : C.Ob) (M : Matrix ι κ X.End) (i) :
    X.cproj i ⊚ₜ X.opM M = cdesc (M i) :=
  Hom.ext (X.pr_opMat M i)

theorem opM_cinc (X : C.Ob) (M : Matrix ι κ X.End) (k) :
    X.opM M ⊚ₜ X.cinc k = clift (fun i ↦ M i k) :=
  Hom.ext (X.opMat_inc M k)

@[simp] theorem cproj_opM_cinc (X : C.Ob) (M : Matrix ι κ X.End) (i k) :
    X.cproj i ⊚ₜ X.opM M ⊚ₜ X.cinc k = M i k := by
  rw [opM_cinc, cproj_clift]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
