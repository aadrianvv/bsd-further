/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Algebra.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Tensor endomorphisms

Tensor operations on bundled Hom and End:

* `f.tensor g`
* `X.endRight Y : X.End →+* (X * Y).End`
* `X.endLeft Y : X.End →+* (Y * X).End`
* `endRightAlg` and `endLeftAlg` in linear case
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr

variable {C : Sheet} [C.Tensor] {X X' X'' Y Y' Y'' : C.Ob}

namespace Hom

def tensor (f : X.Hom X') (g : Y.Hom Y') : (X * Y).Hom (X' * Y') :=
  ⟨f.arr * g.arr, ⟨(Tensor.src_mul ..).trans (by simp),
    (Tensor.tgt_mul ..).trans (by simp)⟩⟩

@[simp] theorem arr_tensor (f : X.Hom X') (g : Y.Hom Y') :
    (f.tensor g).arr = f.arr * g.arr := rfl

variable (f f' : X.Hom X') (g g' : Y.Hom Y')

@[simp] theorem tensor_zero : f.tensor (0 : Y.Hom Y') = 0 := by apply ext; simp
@[simp] theorem zero_tensor : (0 : X.Hom X').tensor g = 0 := by apply ext; simp

theorem tensor_add : f.tensor (g + g') = f.tensor g + f.tensor g' :=
  ext (mul_add_arr _ (g.par g'))

theorem add_tensor : (f + f').tensor g = f.tensor g + f'.tensor g :=
  ext (add_mul_arr (f.par f') _)

section
variable {ι : Type*}

theorem tensor_sum (s : Finset ι) (a : ι → Y.Hom Y') :
    f.tensor (∑ i ∈ s, a i) = ∑ i ∈ s, f.tensor (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, tensor_add, ih, Finset.sum_insert h]

theorem sum_tensor (s : Finset ι) (a : ι → X.Hom X') :
    (∑ i ∈ s, a i).tensor g = ∑ i ∈ s, (a i).tensor g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, add_tensor, ih, Finset.sum_insert h]

end

@[simp] theorem one_tensor_one : (1 : X.End).tensor (1 : Y.End) = 1 :=
  ext (Ob.id_mul X Y).symm

theorem tensor_comp_tensor (h : X'.Hom X'') (i : Y'.Hom Y'') :
    (h.tensor i).comp (f.tensor g) = (h.comp f).tensor (i.comp g) :=
  ext (comp_mul_comp (by simp) (by simp)).symm

theorem tensor_mul_tensor (a a' : X.End) (b b' : Y.End) :
    a.tensor b * a'.tensor b' = (a * a').tensor (b * b') :=
  tensor_comp_tensor ..

end Hom

/-- Tensor on right with identity. -/
def endRight (X Y : C.Ob) : X.End →+* (X * Y).End where
  toFun a := a.tensor 1
  map_add' a a' := Hom.add_tensor a a' 1
  map_zero' := Hom.zero_tensor 1
  map_mul' a b := by rw [Hom.tensor_mul_tensor, mul_one]
  map_one' := Hom.one_tensor_one

/-- Tensor on left with identity. -/
def endLeft (X Y : C.Ob) : X.End →+* (Y * X).End where
  toFun a := (1 : Y.End).tensor a
  map_add' a a' := Hom.tensor_add 1 a a'
  map_zero' := Hom.tensor_zero 1
  map_mul' a b := by rw [Hom.tensor_mul_tensor, mul_one]
  map_one' := Hom.one_tensor_one

section
variable (X Y)

@[simp] theorem arr_endRight (a : X.End) : (X.endRight Y a).arr = a.arr * Y.id := rfl
@[simp] theorem arr_endLeft (a : X.End) : (X.endLeft Y a).arr = Y.id * a.arr := rfl

end

variable {K : Type*} [Field K] [C.Linear K] [C.Compatible K]

namespace Hom

@[simp] theorem algebraMap_tensor_one (a : K) :
    (algebraMap K X.End a).tensor (1 : Y.End) = algebraMap K (X * Y).End a :=
  ext (Compatible.tensor X Y a).symm

@[simp] theorem one_tensor_algebraMap (a : K) :
    (1 : X.End).tensor (algebraMap K Y.End a) = algebraMap K (X * Y).End a := by
  apply ext
  show X.id * Y.sca a = (X * Y).sca a
  apply (mono_swap X Y).cancel (by simp) (by simp)
  rw [swap_nat_on (show X.id :ₒ X ⟶ X from ⟨rfl,rfl⟩) (Y.sca_on a), ← Compatible.tensor,
      comp_sca a (src_swap X Y), sca_comp a (tgt_swap X Y)]

variable (f : X.Hom X') (g : Y.Hom Y')

end Hom

def endRightAlg (X Y : C.Ob) (K : Type*) [Field K] [C.Linear K] [C.Compatible K] :
    X.End →ₐ[K] (X * Y).End where
  __ := X.endRight Y
  commutes' a := Hom.algebraMap_tensor_one a

def endLeftAlg (X Y : C.Ob) (K : Type*) [Field K] [C.Linear K] [C.Compatible K] :
    X.End →ₐ[K] (Y * X).End where
  __ := X.endLeft Y
  commutes' a := Hom.one_tensor_algebraMap a

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
