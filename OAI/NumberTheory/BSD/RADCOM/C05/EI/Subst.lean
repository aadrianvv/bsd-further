/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe

/-!
# Block substitutions

Lattice degrees change by `pull`; tests by `push`; evaluation changes via
`vec` on vectors. Here are composition, evaluation, surjectivity and
continuity APIs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.Subst

open Matrix
open scoped Matrix.Norms.Frobenius

variable {B : Blocks} {v w u : Dims B}

theorem mat_injective : Function.Injective (mat (v := v) (w := w)) :=
  fun _ _ h => Subst.ext h

instance : Zero (Subst v w) := ⟨⟨0⟩⟩
instance : Add (Subst v w) := ⟨fun A C => ⟨A.mat + C.mat⟩⟩
instance : Sub (Subst v w) := ⟨fun A C => ⟨A.mat - C.mat⟩⟩
instance : Neg (Subst v w) := ⟨fun A => ⟨-A.mat⟩⟩
instance : SMul ℕ (Subst v w) := ⟨fun c A => ⟨c • A.mat⟩⟩
instance : SMul ℤ (Subst v w) := ⟨fun c A => ⟨c • A.mat⟩⟩
instance : SMul ℝ (Subst v w) := ⟨fun c A => ⟨c • A.mat⟩⟩

@[simp] theorem mat_zero (i : B) : (0 : Subst v w).mat i = 0 := rfl
@[simp] theorem mat_add (A C : Subst v w) (i : B) : (A + C).mat i = A.mat i + C.mat i := rfl
@[simp] theorem mat_sub (A C : Subst v w) (i : B) : (A - C).mat i = A.mat i - C.mat i := rfl
@[simp] theorem mat_neg (A : Subst v w) (i : B) : (-A).mat i = -(A.mat i) := rfl
@[simp] theorem mat_smul (c : ℝ) (A : Subst v w) (i : B) : (c • A).mat i = c • A.mat i := rfl

instance : AddCommGroup (Subst v w) := fast_instance%
  mat_injective.addCommGroup mat rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Subst v w) := fast_instance%
  Function.Injective.module ℝ ⟨⟨mat, rfl⟩, fun _ _ => rfl⟩ mat_injective (fun _ _ => rfl)

def matsEquiv (v w : Dims B) : Subst v w ≃ₗ[ℝ] ((i : B) → Matrix (v i) (w i) ℝ) where
  toFun := mat
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def proj (v w : Dims B) (i : B) : Subst v w →ₗ[ℝ] Matrix (v i) (w i) ℝ where
  toFun A := A.mat i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem proj_apply (A : Subst v w) (i : B) : proj v w i A = A.mat i := rfl

instance : NormedAddCommGroup (Subst v w) := fast_instance%
  NormedAddCommGroup.induced _ _ (matsEquiv v w) mat_injective

instance : NormedSpace ℝ (Subst v w) := fast_instance%
  NormedSpace.induced ℝ _ _ (matsEquiv v w)

instance : FiniteDimensional ℝ (Subst v w) :=
  .of_injective (matsEquiv v w).toLinearMap mat_injective

theorem norm_mat_le (A : Subst v w) (i : B) : ‖A.mat i‖ ≤ ‖A‖ := norm_le_pi_norm A.mat i

variable (S : Subst v w) (T : Subst w u)

@[simp] theorem mat_id (v : Dims B) (i : B) : (id v).mat i = 1 := rfl
@[simp] theorem mat_comp (i : B) : (S.comp T).mat i = S.mat i * T.mat i := rfl
@[simp] theorem mat_transpose (i : B) : S.transpose.mat i = (S.mat i)ᵀ := rfl

@[simp] theorem transpose_id (v : Dims B) : (id v).transpose = id v :=
  mat_injective (funext fun _ => transpose_one)

theorem transpose_comp : (S.comp T).transpose = T.transpose.comp S.transpose :=
  mat_injective (funext fun i => Matrix.transpose_mul (S.mat i) (T.mat i))

@[simp] theorem id_comp : (id v).comp S = S := by ext; simp
@[simp] theorem comp_id : S.comp (id w) = S := by ext; simp

@[simp] theorem vec_id (v : Dims B) (i : B) : (id v).vec i = LinearMap.id :=
  LinearMap.ext fun x => one_mulVec x

theorem vec_comp (i : B) (x : u i → ℝ) :
    (S.comp T).vec i x = S.vec i (T.vec i x) := (mulVec_mulVec _ _ _).symm

def ofVec (v w : Dims B) (f : ∀ i, (w i → ℝ) →ₗ[ℝ] v i → ℝ) : Subst v w :=
  ⟨fun i => Matrix.toLin'.symm (f i)⟩

theorem toLin'_mat (i : B) : Matrix.toLin' (S.mat i) = S.vec i :=
  Matrix.toLin'_apply' _

@[simp] theorem vec_ofVec (v w : Dims B) (f : ∀ i, (w i → ℝ) →ₗ[ℝ] v i → ℝ) (i : B) :
    (ofVec v w f).vec i = f i := by
  rw [← toLin'_mat]
  exact Matrix.toLin'.apply_symm_apply _

theorem ext_vec {S S' : Subst v w} (h : ∀ i x, S.vec i x = S'.vec i x) : S = S' :=
  mat_injective (funext fun i => Matrix.toLin'.injective <| by
    rw [toLin'_mat, toLin'_mat]
    exact LinearMap.ext (h i))

@[simp] theorem probe_mk (i : B) (x : w i → ℝ) :
    S.probe ⟨i, x⟩ = ⟨i, S.vec i x⟩ := rfl

@[simp] theorem idx_probe (p : Probe w) : (S.probe p).idx = p.idx := rfl

@[simp] theorem k_probe (p q : Probe w) : (S.probe p).k (S.probe q) = p.k q := rfl

theorem pull_block (A : Form v) (i : B) :
    S.pull A i = SymMat.pull (S.mat i) (A i) := rfl

theorem ev_pull (A : Form v) (i : B) (x y : w i → ℝ) :
    (S.pull A).ev i x y = A.ev i (S.vec i x) (S.vec i y) :=
  SymMat.ev_pull _ _ _ _

@[simp] theorem pull_id (A : Form v) : (id v).pull A = A :=
  Form.ext_ev fun i x => by rw [ev_pull, vec_id, LinearMap.id_apply]

theorem pull_comp (A : Form v) : (S.comp T).pull A = T.pull (S.pull A) :=
  Form.ext_ev fun i x => by rw [ev_pull, ev_pull, ev_pull, vec_comp]

theorem push_eq : S.push = S.transpose.pull := rfl

@[simp] theorem pull_transpose : S.transpose.pull = S.push := rfl

@[simp] theorem push_id (X : Form v) : (id v).push X = X := by rw [push_eq, transpose_id, pull_id]

theorem push_comp (X : Form u) : (S.comp T).push X = S.push (T.push X) := by
  rw [push_eq, transpose_comp, pull_comp, pull_transpose, pull_transpose]

theorem push_xy (i : B) (x y : w i → ℝ) :
    S.push (Form.xy w i x y) = Form.xy v i (S.vec i x) (S.vec i y) := by
  apply Form.dot_injective
  exact LinearMap.ext fun A => by rw [← dot_pull, Form.xy_dot, Form.xy_dot, ev_pull]

theorem push_sq (i : B) (x : w i → ℝ) :
    S.push (Form.sq w i x) = Form.sq v i (S.vec i x) :=
  S.push_xy i x x

theorem push_probe_xy (p q : Probe w) :
    S.push (p.xy q) = (S.probe p).xy (S.probe q) := by
  induction p, q using Probe.pair_cases with
  | same => simp [push_xy]
  | diff p q h =>
    rw [Probe.xy_zero h, map_zero, Probe.xy_zero]
    exact h

theorem push_probe_sq (p : Probe w) : S.push p.sq = (S.probe p).sq :=
  S.push_sq p.idx p.vec

@[simp] theorem euler_id (e : Euler v) : (id v).euler e = e :=
  Euler.ext fun X Y => by rw [euler_apply, push_id, push_id]

theorem euler_comp (e : Euler v) : (S.comp T).euler e = T.euler (S.euler e) :=
  Euler.ext fun X Y => by rw [euler_apply, euler_apply, euler_apply, push_comp, push_comp]

theorem pull_mono : Monotone S.pull := fun _ _ h => Form.le_iff.mpr fun i =>
  SymMat.pull_mono _ (Form.le_iff.mp h i)

theorem pull_nonneg {A : Form v} (ha : 0 ≤ A) : 0 ≤ S.pull A := by
  simpa only [map_zero] using S.pull_mono ha

theorem push_nonneg {X : Form w} (hx : 0 ≤ X) : 0 ≤ S.push X := S.transpose.pull_nonneg hx

def Surj : Prop := ∀ i, Function.Surjective (S.vec i)
def Inj : Prop := ∀ i, Function.Injective (S.vec i)

variable {S T}

theorem surj_iff : S.Surj ↔ ∃ R : Subst w v, S.comp R = id v := by
  constructor
  · intro h
    choose f hf using fun i =>
      (S.vec i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (h i))
    exact ⟨ofVec w v f, ext_vec fun i x => by
      rw [vec_comp, vec_ofVec, ← LinearMap.comp_apply, hf, vec_id]⟩
  · rintro ⟨R,h⟩ i x
    exact ⟨R.vec i x, by rw [← vec_comp, h, vec_id, LinearMap.id_apply]⟩

theorem inj_iff : S.Inj ↔ ∃ R : Subst w v, R.comp S = id w := by
  constructor
  · intro h
    choose f hf using fun i =>
      (S.vec i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (h i))
    exact ⟨ofVec w v f, ext_vec fun i x => by
      rw [vec_comp, vec_ofVec, ← LinearMap.comp_apply, hf, vec_id]⟩
  · rintro ⟨R,h⟩ i x y hxy
    have t := congrArg (R.vec i) hxy
    rwa [← vec_comp, ← vec_comp, h, vec_id, LinearMap.id_apply, LinearMap.id_apply] at t

theorem Surj.transpose (h : S.Surj) : S.transpose.Inj := by
  obtain ⟨R,h⟩ := surj_iff.mp h
  exact inj_iff.mpr ⟨R.transpose, by rw [← transpose_comp, h, transpose_id]⟩

theorem Inj.pull_PD (h : S.Inj) {A : Form v} (ha : A.PD) : (S.pull A).PD := by
  intro i x hx
  rw [← Form.ev_eq, ev_pull]
  exact ha i _ ((h i).ne hx |>.trans_eq (map_zero _))

theorem Surj.push_PD (h : S.Surj) {X : Form w} (hx : X.PD) : (S.push X).PD :=
  h.transpose.pull_PD hx

variable (S T)

theorem norm_le_iff {c : ℝ} (hc : 0 ≤ c) :
    ‖S‖ ≤ c ↔ ∀ i, ‖S.mat i‖ ≤ c := pi_norm_le_iff_of_nonneg hc

@[simp] theorem norm_transpose : ‖S.transpose‖ = ‖S‖ := by
  apply le_antisymm
  · rw [norm_le_iff _ (norm_nonneg _)]
    simpa only [mat_transpose, frobenius_norm_transpose] using S.norm_mat_le
  · rw [norm_le_iff _ (norm_nonneg _)]
    simpa only [mat_transpose, frobenius_norm_transpose] using S.transpose.norm_mat_le

theorem norm_pull_le (A : Form v) : ‖S.pull A‖ ≤ ‖S‖ ^ 2 * ‖A‖ := by
  rw [pow_two, mul_right_comm, Form.norm_le_iff (by positivity)]
  intro i
  rw [← SymMat.norm_mat, pull_block, SymMat.mat_pull]
  apply (frobenius_norm_mul _ _).trans
  refine mul_le_mul ((frobenius_norm_mul _ _).trans ?_) (norm_mat_le _ _)
    (norm_nonneg _) (by positivity)
  rw [frobenius_norm_transpose, SymMat.norm_mat]
  exact mul_le_mul (norm_mat_le _ _) (Form.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

theorem norm_push_le (X : Form w) : ‖S.push X‖ ≤ ‖S‖ ^ 2 * ‖X‖ := by
  simpa only [norm_transpose, pull_transpose] using S.transpose.norm_pull_le X

open Filter Topology

variable {α : Type*} [TopologicalSpace α] {s : α → Subst v w}

end OAI.NumberTheory.BSD.RADCOM.Energy.Subst
