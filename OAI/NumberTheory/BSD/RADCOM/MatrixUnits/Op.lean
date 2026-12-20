/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits
public import Mathlib.Data.Matrix.Basis

/-!
# The matrix-ring action

`MatrixUnits.act` extends the action of matrix units to square matrices with entries
in a commuting algebra.
-/

@[expose] public section

open Matrix

namespace OAI.NumberTheory.BSD.RADCOM.MatrixUnits

variable (I R : Type*) [Fintype I] [Semiring R]

@[simps]
def std [DecidableEq I] : MatrixUnits I (Matrix I I R) where
  e i j := Matrix.single i j 1
  mul_same i j k := by rw [single_mul_single_same, one_mul]
  mul_ne _ _ _ _ h := single_mul_single_of_ne _ _ _ _ h _
  sum := sum_single_one

variable {I R}
variable (m : MatrixUnits I R)

/-- The basic additive operation. -/
def op : Matrix I I R →+ R where
  toFun A := ∑ i, ∑ j, A i j * m.e i j
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma op_apply (A : Matrix I I R) : m.op A = ∑ i, ∑ j, A i j * m.e i j := rfl

lemma e_mul_op (A : Matrix I I R) (hc : ∀ i j k l, Commute (m.e i j) (A k l)) (i j : I) :
    m.e i j * m.op A = ∑ k, A j k * m.e i k := by
  classical
  rw [op_apply, Finset.sum_comm]
  simp [Finset.mul_sum, fun k l => (hc i j k l).left_comm, m.mul, mul_ite]

lemma op_mul (A B : Matrix I I R) (hc : ∀ i j k l, Commute (m.e i j) (B k l)) :
    m.op (A * B) = m.op A * m.op B := by
  rw [m.op_apply (A * B), m.op_apply A]
  simp only [Finset.sum_mul, Matrix.mul_apply, mul_assoc, m.e_mul_op B hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

variable [DecidableEq I]

lemma op_diagonal (f : I → R) :
    m.op (diagonal f) = ∑ i, f i * m.e i i := by
  simp [op_apply, diagonal_apply, ite_mul]

@[simp]
lemma op_scalar (x : R) :
    m.op (scalar I x) = x := by
  rw [scalar_apply, op_diagonal, ← Finset.mul_sum, m.sum, mul_one]

@[simp]
lemma op_one : m.op 1 = 1 := by simpa only [map_one] using m.op_scalar 1

variable {k S : Type*} [CommSemiring k] [Semiring S] [Algebra k R] [Algebra k S]
variable (B : S →ₐ[k] R)

def act (hc : ∀ i j s, Commute (m.e i j) (B s)) :
    Matrix I I S →ₐ[k] R where
  toFun A := m.op (A.map B)
  map_one' := by rw [Matrix.map_one, m.op_one] <;> simp
  map_zero' := by rw [Matrix.map_zero, map_zero]; exact map_zero B
  map_add' _ _ := by rw [Matrix.map_add, map_add]; exact map_add B
  map_mul' _ _ := by rw [Matrix.map_mul]; exact m.op_mul _ _ (fun _ _ _ _ => hc ..)
  commutes' x := by
    have e : (algebraMap k (Matrix I I S) x).map B = scalar I (algebraMap k R x) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, scalar_apply, diagonal_apply, apply_ite B]
    rw [e, m.op_scalar]

variable (hc : ∀ i j s, Commute (m.e i j) (B s))

lemma act_apply (A : Matrix I I S) :
    m.act B hc A = ∑ i, ∑ j, B (A i j) * m.e i j := rfl

lemma act_diagonal (f : I → S) :
    m.act B hc (diagonal f) = ∑ i, B (f i) * m.e i i := by
  simp [act_apply, diagonal_apply, apply_ite B, ite_mul]

lemma e_mul_act (A : Matrix I I S) (i j : I) :
    m.e i j * m.act B hc A = ∑ k, B (A j k) * m.e i k :=
  m.e_mul_op (A.map B) (fun _ _ _ _ => hc ..) i j

end OAI.NumberTheory.BSD.RADCOM.MatrixUnits
