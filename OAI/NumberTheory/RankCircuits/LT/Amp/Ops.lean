/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

section push
variable {p : X → Y} {q : Y → Z}

/-- Pushforward (zero unless the map is continuous). -/
def push (p : X → Y) (A : Amp X) : Amp Y := by
  classical
  refine if h : Continuous p then build (fun f => A (fun x => f (p x))) ?_ else 0
  constructor
  · intro f g hf hg; exact A.eval_add (hf.comp h) (hg.comp h)
  · intro c f hf; exact A.eval_left c (hf.comp h)
  obtain ⟨C,s,hs,H⟩ := A.bounded
  exact ⟨C,_,hs.image h,H.nonneg,fun hf _ hr b =>
    H.le (hf.comp h) hr (fun x hx => b (p x) ⟨x,hx,rfl⟩)⟩

lemma push_apply (A : Amp X) (hp : Continuous p) {f : Y → ℂ} (hf : Continuous f) :
    A.push p f = A (fun x => f (p x)) := by
  rw [push, dite_eq_left hp, build_apply _ hf]

lemma push_of_not_continuous (A : Amp X) (hp : ¬Continuous p) : A.push p = 0 := by
  rw [push, dite_eq_right hp]

def pushLinear (p : X → Y) : Amp X →ₗ[ℂ] Amp Y where
  toFun := push p
  map_add' A B := by
    by_cases hp : Continuous p
    · ext f hf; simp only [add_apply,push_apply _ hp hf]
    simp only [push_of_not_continuous _ hp, add_zero]
  map_smul' c A := by
    change push p (c • A) = c • push p A
    by_cases hp : Continuous p
    · ext f hf; simp only [smul_apply,push_apply _ hp hf]
    simp only [push_of_not_continuous _ hp, smul_zero]

@[simp] lemma pushLinear_apply (p : X → Y) (A : Amp X) :
    pushLinear p A = push p A := rfl


@[simp] lemma push_zero (p : X → Y)  :
    push p 0 = 0 :=
  map_zero (pushLinear p)

lemma push_add (p : X → Y) (A B : Amp X) :
    push p (A+B) = push p A + push p B :=
  map_add (pushLinear p) A B

lemma push_sub (p : X → Y) (A B : Amp X) :
    push p (A-B) = push p A - push p B :=
  map_sub (pushLinear p) A B

lemma push_smul (p : X → Y) (c : ℂ) (A : Amp X) :
    push p (c • A) = c • push p A :=
  map_smul (pushLinear p) c A

lemma Bound.push (h : A.Bound C s) (p : X → Y) : (A.push p).Bound C (p '' s) := by
  by_cases hp : Continuous p
  · refine ⟨h.nonneg,?_⟩
    intro f hf r hr b
    rw [push_apply _ hp hf]
    exact h.le (hf.comp hp) hr (fun x hx => b (p x) ⟨x,hx,rfl⟩)
  rw [push_of_not_continuous _ hp]
  exact (bound_zero _).mono h.nonneg (Set.Subset.refl _)

lemma Within.push (h : A.Within s) (p : X → Y) : (A.push p).Within (p '' s) := by
  by_cases hp : Continuous p
  · intro f g hf hg e
    rw [push_apply _ hp hf,push_apply _ hp hg]
    exact h (hf.comp hp) (hg.comp hp) (fun x hx => e ⟨x,hx,rfl⟩)
  rw [push_of_not_continuous _ hp]
  exact within_zero _

lemma Within.push_eq (h : A.Within s) {p' : X → Y}
    (hp : Continuous p) (hp' : Continuous p') (e : Set.EqOn p p' s) :
    A.push p = A.push p' := by
  ext f hf
  rw [push_apply _ hp hf,push_apply _ hp' hf]
  exact h (hf.comp hp) (hf.comp hp') (fun _ hx => congrArg _ (e hx))

lemma push_point (hp : Continuous p) (x : X) : (point x).push p = point (p x) := by
  ext f hf
  rw [push_apply _ hp hf, point_apply _ hf, point_apply _ (by fun_prop)]

@[simp] lemma push_id (A : Amp X) : A.push id = A := by
  ext f hf; exact A.push_apply continuous_id hf

lemma push_push (A : Amp X) (hp : Continuous p) (hq : Continuous q) :
    (A.push p).push q = A.push (fun x => q (p x)) := by
  ext f hf
  rw [push_apply _ hq hf,push_apply _ hp (by fun_prop),push_apply _ (by fun_prop) hf]

end push

section weigh
variable {p : X → ℂ}

lemma weighAux (h : A.Bound C s) (hp : Continuous p) (hr : 0 ≤ C')
    (b : ∀ x ∈ s, ‖p x‖ ≤ C') :
    Estimate (fun f => A (fun x => p x * f x)) (C*C') s := by
  refine ⟨mul_nonneg h.nonneg hr,?_⟩
  intro f hf r hr' b'
  rw [mul_assoc]
  exact h.le (hp.mul hf) (mul_nonneg hr hr') (fun x hx => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (b x hx) (b' x hx) (norm_nonneg _) hr)

/-- Multiply by continuous density (zero if discontinuous). -/
def weigh (p : X → ℂ) (A : Amp X) : Amp X := by
  classical
  refine if hp : Continuous p then build (fun f => A (fun x => p x * f x)) ?_ else 0
  constructor
  · intro f g hf hg
    simp only [mul_add]
    exact A.eval_add (hp.mul hf) (hp.mul hg)
  · intro c f hf
    simp only [mul_left_comm _ c]
    exact A.eval_left _ (hp.mul hf)
  obtain ⟨_,s,hs,H⟩ := A.bounded
  obtain ⟨r,b⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  exact ⟨_,_,hs,weighAux H hp (le_max_left 0 r)
    (fun x hx => (b x hx).trans (le_max_right _ _))⟩

lemma weigh_apply (A : Amp X) (hp : Continuous p) (hf : Continuous f) :
    A.weigh p f = A (fun x => p x * f x) := by
  rw [weigh, dite_eq_left hp, build_apply _ hf]

lemma weigh_of_not_continuous (A : Amp X) (hp : ¬Continuous p) : A.weigh p = 0 := by
  rw [weigh, dite_eq_right hp]

def weighLinear (p : X → ℂ) : Amp X →ₗ[ℂ] Amp X where
  toFun := weigh p
  map_add' A B := by
    by_cases hp : Continuous p
    · ext f hf; simp only [add_apply,weigh_apply _ hp hf]
    simp only [weigh_of_not_continuous _ hp, add_zero]
  map_smul' c A := by
    change weigh p (c • A) = c • weigh p A
    by_cases hp : Continuous p
    · ext f hf; simp only [smul_apply,weigh_apply _ hp hf]
    simp only [weigh_of_not_continuous _ hp, smul_zero]

@[simp] lemma weighLinear_apply (p : X → ℂ) (A : Amp X) :
    weighLinear p A = weigh p A := rfl


lemma weigh_const (A : Amp X) (c : ℂ) : A.weigh (fun _ => c) = c • A := by
  ext f hf; rw [weigh_apply _ continuous_const hf,eval_left _ _ hf,smul_apply]

lemma Within.weigh_eq (h : A.Within s) (hf : Continuous f) (hg : Continuous g)
    (e : Set.EqOn f g s) :
    A.weigh f = A.weigh g := by
  ext φ hφ
  rw [weigh_apply _ hf hφ, weigh_apply _ hg hφ]
  exact h (by fun_prop) (by fun_prop) (fun x hx => by rw [e hx])

end weigh

end OAI.NumberTheory.RankCircuits.LT.Amp
