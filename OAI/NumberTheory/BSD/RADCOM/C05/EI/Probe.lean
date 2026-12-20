/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Probe algebra and positivity

For Q we prove positivity on four positive arguments. Also positivity
of the subtracted term `bonus` on two positive tests, when the first
two arguments coincide; and the bound by the outer term for positive input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy

variable {B : Blocks} {v : Dims B}

namespace Form

theorem sq_smul (c : ℝ) (i : B) (x : v i → ℝ) :
    sq v i (c • x) = c ^ 2 • sq v i x := by
  simp only [sq, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

theorem sq_add (i : B) (x y : v i → ℝ) :
    sq v i (x+y) = sq v i x + (2:ℝ) • xy v i x y + sq v i y := by
  simp only [sq, map_add, LinearMap.add_apply, xy_comm _ y x, two_smul ℝ]
  abel

theorem sq_add_smul (c : ℝ) (i : B) (x y : v i → ℝ) :
    sq v i (x + c • y) = sq v i x + (2*c) • xy v i x y + c^2 • sq v i y := by
  rw [sq_add, map_smul, smul_smul, sq_smul]

theorem ev_sq_le {A : Form v} (h : 0 ≤ A) (i : B) (x y : v i → ℝ) :
    A.ev i x y ^ 2 ≤ A.ev i x x * A.ev i y y :=
  SymMat.ev_sq_le (nonneg_iff.mp h i) x y

end Form

namespace Probe

instance : MulAction ℝ (Probe v) where
  one_smul p := congrArg (mk p.idx) (one_smul ℝ p.vec)
  mul_smul c d p := congrArg (mk p.idx) (mul_smul c d p.vec)

@[simp] theorem idx_smul (c : ℝ) (p : Probe v) : (c • p).idx = p.idx := rfl
@[simp] theorem smul_mk (c : ℝ) (i : B) (x : v i → ℝ) :
    c • (mk (v := v) i x) = mk i (c • x) := rfl

theorem xy_zero {p q : Probe v} (h : p.idx ≠ q.idx) : p.xy q = 0 := dite_eq_right h
theorem k_zero {p q : Probe v} (h : p.idx ≠ q.idx) : p.k q = 0 := ite_eq_right h

@[simp] theorem xy_self (p : Probe v) : p.xy p = p.sq := by cases p; simp
@[simp] theorem k_self (p : Probe v) : p.k p = B.κ p.idx := ite_eq_left rfl

/-- Case analysis on two probes. -/
@[elab_as_elim]
theorem pair_cases {motive : Probe v → Probe v → Prop}
    (p q : Probe v) (same : ∀ i x y, motive (mk i x) (mk i y))
    (diff : ∀ p q, p.idx ≠ q.idx → motive p q) : motive p q := by
  by_cases h : p.idx = q.idx
  · obtain ⟨i,x⟩ := p; obtain ⟨j,y⟩ := q
    change i = j at h
    subst j; exact same i x y
  · exact diff p q h

theorem k_comm (p q : Probe v) : p.k q = q.k p := by
  induction p, q using pair_cases with
  | same => simp
  | diff p q h => rw [k_zero h, k_zero h.symm]

theorem xy_comm (p q : Probe v) : p.xy q = q.xy p := by
  induction p, q using pair_cases with
  | same => rw [mk_xy, mk_xy, Form.xy_comm]
  | diff p q h => rw [xy_zero h, xy_zero h.symm]

theorem k_nonneg (p q : Probe v) : 0 ≤ p.k q := by
  rw [k]; split
  · exact (B.pos _).le
  · exact le_rfl

theorem k_le_one (p q : Probe v) : p.k q ≤ 1 := by
  rw [k]; split
  · exact B.le _
  · exact zero_le_one

theorem sq_smul (c : ℝ) (p : Probe v) : (c • p).sq = c^2 • p.sq :=
  Form.sq_smul c p.idx p.vec

theorem smul_xy (c : ℝ) (p q : Probe v) : (c • p).xy q = c • p.xy q := by
  induction p, q using pair_cases with
  | same => simp
  | diff p q h =>
    rw [xy_zero (p := c • p) (q := q) h, xy_zero h, smul_zero]

theorem xy_smul (c : ℝ) (p q : Probe v) : p.xy (c • q) = c • p.xy q := by
  rw [xy_comm, smul_xy, xy_comm]

@[simp] theorem smul_k (c : ℝ) (p q : Probe v) : (c • p).k q = p.k q := rfl
@[simp] theorem k_smul (c : ℝ) (p q : Probe v) : p.k (c • q) = p.k q := rfl

theorem cs (p q : Probe v) {A : Form v} (h : 0 ≤ A) :
    (p.xy q).dot A ^ 2 ≤ p.sq.dot A * q.sq.dot A := by
  induction p, q using pair_cases with
  | same =>
    rw [mk_xy, Form.xy_dot, mk_sq, mk_sq, Form.sq_dot, Form.sq_dot]
    exact Form.ev_sq_le h _ _ _
  | diff p q hne =>
    rw [xy_zero hne, map_zero, LinearMap.zero_apply, zero_pow (by decide)]
    exact mul_nonneg (Form.dot_nonneg p.sq_nonneg h) (Form.dot_nonneg q.sq_nonneg h)

end Probe

/-- Two-by-two positivity, in a form used repeatedly for Q, the Lorentz
cone criterion and charge expansions. -/
theorem det_pair_nonneg {a b a' b' z z' k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hz' : z'^2 ≤ a'*b')
    (hk : |k| ≤ 1) :
    0 ≤ a*b' + a'*b - 2*k*z*z' := by
  rw [sub_nonneg]
  apply le_of_sq_le_sq _ (by positivity)
  have hk' : k ^ 2 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (abs_nonneg k) hk 2)
  calc
    _ = 4 * (k^2 * (z^2 * z'^2)) := by ring
    _ ≤ 4 * (1 * ((a*b) * (a'*b'))) := by gcongr
    _ ≤ _ := by linarith only [_root_.sq_nonneg (a*b' - a'*b)]

theorem Probe.mix_nonneg (p q : Probe v) {a b z k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b) (hk : |k| ≤ 1) :
    0 ≤ a • q.sq + b • p.sq - (2*k*z) • p.xy q := by
  rw [Form.nonneg_iff_dot]
  intro X hx
  rw [Form.dot_comm, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm b]
  exact det_pair_nonneg ha hb hz (Form.dot_nonneg p.sq_nonneg hx)
    (Form.dot_nonneg q.sq_nonneg hx) (p.cs q hx) hk

namespace Euler

/-- Nonnegativity on positive pairs. -/
def Nonneg (e : Euler v) : Prop := ∀ ⦃X Y⦄, 0 ≤ X → 0 ≤ Y → 0 ≤ e X Y

end Euler

end OAI.NumberTheory.BSD.RADCOM.Energy
