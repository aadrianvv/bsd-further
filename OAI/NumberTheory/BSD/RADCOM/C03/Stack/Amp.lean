/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ops
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Collect
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnSide

/-!
# Column bundles

* The stable amplification of a form via a column frame.
* Compatibility with plus, products, change by isomorphism.
* Preservation of stable decompositions (`Stable.collect`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict]
variable {A B : W.C.Ob} {X Y : W.G.Ob}

namespace Form

theorem stable_amp (h : W.Form A X) (p : X.Col) :
    W.Stable p.stack (fun _ => A) (W.amp p A) :=
  W.stable_total p.stack fun i => (p.part i).symm ▸ h

theorem amp (h : W.Form A X) (p : X.Col) :
    W.Form (W.amp p A) p.total :=
  (h.stable_amp p).toForm

theorem amp_oneCol (h : W.Form A X) :
    W.amp X.oneCol A = A :=
  h.stable_single.total_eq

theorem amp_plus (h : W.Form A X) (p q : X.Col) :
    W.amp (p.plus q) A = W.amp p A ⊞ W.amp q A := by
  have k := (h.stable_amp p).plus (h.stable_amp q)
  have e : Sum.elim (fun _ : p.I => A) (fun _ : q.I => A) = fun _ => A :=
    funext fun i => by cases i <;> rfl
  rw [e] at k
  exact k.total_eq

theorem stable_cols (h : W.Form A X) (ι : Type*) [Finite ι] :
    W.Stable (X.colsStack ι) (fun _ => A) (A.cols ι) :=
  W.stable_stack_canon (fun _ => h)

theorem amp_tensor (h : W.Form A X) (k : W.Form B Y)
    (p : X.Col) (q : Y.Col) :
    W.amp (p.tensor q) (A * B) = W.amp p A * W.amp q B :=
  ((h.stable_amp p).tensor (k.stable_amp q)).total_eq

theorem amp_tensorLeft (h : W.Form A X) (k : W.Form B Y) (p : X.Col) :
    W.amp (p.tensorLeft Y) (B * A) = B * W.amp p A :=
  ((h.stable_amp p).tensorLeft k).total_eq

end Form

variable {f : W.G.Arr}

theorem Isom.amp_repart (h : W.Isom A B f)
    (p : Y.Col) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    W.amp (p.repart hf hi) A = W.amp p B := by
  apply Stable.total_eq
  exact ((h.form_right hf.tgt).stable_amp p).repart
    (p := fun _ => X) (e := fun _ => f)
    (he := fun i => (p.part i).symm ▸ hf) (hi := fun _ => hi) (fun _ => h)

/-! ## Amplifying stable decompositions -/

namespace Stable

variable {ι κ : Type*} [Finite ι] [Finite κ]
variable {s t : W.G.Stack ι} {a b : ι → W.C.Ob}

/-- Exchange two levels of stable decompositions. -/
theorem transp {r : ι → W.G.Stack κ} {c : κ → W.G.Stack ι}
    {d : ι → κ → W.C.Ob} {b' : κ → W.C.Ob}
    {e : ∀ i, s.part i = (r i).total}
    {f : ∀ i j, (r i).part j = (c j).part i}
    (h : W.Stable s a A)
    (k : ∀ i, W.Stable (r i) (d i) (a i))
    (l : ∀ j, W.Stable (c j) (fun i => d i j) (b' j)) :
    W.Stable (s.transp r c e f) b' A := by
  refine Stable.of_prod (e := fun _ => rfl) ?_ l
  rw [Stack.prod_transp]
  exact (h.prod (e := e) k).reindex (Equiv.prodComm _ _)

theorem collect (h : W.Stable s a A) (p : X.Col) (e : s.total = X) :
    W.Stable (p.collect s e) (fun i => (a i).cols p.I) (W.amp p A) := by
  have v : W.Form A X := e ▸ h.toForm
  unfold Ob.Col.collect
  exact (v.stable_amp p).transp (fun _ => h) (fun i => (h.part i).stable_cols p.I)

theorem collect_tensorLeft {q : ι → W.C.Ob}
    (h : W.Stable (s.tensorLeft Y) (fun i => q i * a i) B)
    (ha : ∀ i, W.Form (a i) (s.part i))
    (hq : ∀ i, W.Form (q i) Y)
    (p : X.Col) (e : s.total = X) :
    W.Stable ((p.collect s e).tensorLeft Y) (fun i => q i * (a i).cols p.I)
      (W.amp (p.tensorLeft Y) B) := by
  have v : W.Form B (Y * X) := e ▸ h.toForm
  have t := v.stable_amp (p.tensorLeft Y)
  have k (i) := ((ha i).stable_cols p.I).tensorLeft (hq i)
  refine ⟨t.toForm, fun i => (k i).toForm, ?_, ?_⟩
  · intro i
    refine ((k i).integral_iff_inc t.toForm
      (((p.collect s e).tensorLeft Y).inc_on i)).mpr ?_
    intro j
    rw [Stack.tensorLeft_inc, Stack.tensorLeft_inc,
      ← Arr.id_mul_comp, p.collect_inc_inc, Arr.id_mul_comp]
    · exact (t.inc j).comp (h.inc i)
    · exact ((s.inc_on i).tgt.trans e).trans (p.inc_on j).src.symm
    · simp
  · intro i
    refine ((k i).integral_iff_pr t.toForm
      (((p.collect s e).tensorLeft Y).pr_on i)).mpr ?_
    intro j
    rw [Stack.tensorLeft_pr, Stack.tensorLeft_pr,
      ← Arr.id_mul_comp, p.collect_pr_pr, Arr.id_mul_comp]
    · exact (h.pr i).comp (t.pr j)
    · exact (p.pr_on j).tgt.trans ((s.pr_on i).src.trans e).symm
    · simp

end Stable
end OAI.NumberTheory.BSD.RADCOM.Coh
