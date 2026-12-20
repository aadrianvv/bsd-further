/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors

/-!
# Many tensor factors in Coh

Closure of bundles, integrality, stable stack decompositions
under ordered products.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

theorem isom_one [W.Strict] : W.Isom 1 1 1 := by
  simpa only [Ob.id_one] using W.form_one.isom_id

theorem integral_one [W.Strict] : W.Integral 1 1 1 :=
  W.isom_one.toIntegral

section
variable {ι : Type*} {l : List ι} {s : Finset ι} {A B : ι → W.C.Ob}
  {X : ι → W.G.Ob} {f : ι → W.G.Arr}

variable [W.Strict]

theorem form_list_ten (h : ∀ i ∈ l, W.Form (A i) (X i)) :
    W.Form (l.ten A) (l.ten X) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.form_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem form_ten (h : ∀ i ∈ s, W.Form (A i) (X i)) :
    W.Form (s.ten A) (s.ten X) :=
  W.form_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem form_ten_univ [Fintype ι] (h : ∀ i, W.Form (A i) (X i)) :
    W.Form (Finset.univ.ten A) (Finset.univ.ten X) :=
  W.form_ten (fun i _ => h i)

theorem integral_list_ten (h : ∀ i ∈ l, W.Integral (A i) (B i) (f i)) :
    W.Integral (l.ten A) (l.ten B) (l.ten f) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.integral_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem integral_ten (h : ∀ i ∈ s, W.Integral (A i) (B i) (f i)) :
    W.Integral (s.ten A) (s.ten B) (s.ten f) :=
  W.integral_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem integral_ten_univ [Fintype ι] (h : ∀ i, W.Integral (A i) (B i) (f i)) :
    W.Integral (Finset.univ.ten A) (Finset.univ.ten B) (Finset.univ.ten f) :=
  W.integral_ten (fun i _ => h i)

end

variable [W.Strict]
variable {I : Type} [Fintype I] {γ : I → Type*} [∀ i, Finite (γ i)]

theorem stable_tensors
    {s : ∀ i, W.G.Stack (γ i)} {a : ∀ i, γ i → W.C.Ob} {A : I → W.C.Ob}
    (h : ∀ i, W.Stable (s i) (a i) (A i)) :
    W.Stable (Stack.tensors s)
      (fun p => Finset.univ.ten (fun i => a i (p i))) (Finset.univ.ten A) where
  toForm := W.form_ten_univ (fun i => (h i).toForm)
  part p := W.form_ten_univ (fun i => (h i).part (p i))
  inc p := W.integral_ten_univ (fun i => (h i).inc (p i))
  pr p := W.integral_ten_univ (fun i => (h i).pr (p i))

end OAI.NumberTheory.BSD.RADCOM.Coh
