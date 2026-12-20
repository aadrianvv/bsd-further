/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import OAI.NumberTheory.RankCircuits.Crystal.Series

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {X Y Z : Type*} {p : Fog}
variable {D E : (X → ℂ) → Prop} {f g : X → ℂ}

/-- Integral span. -/
inductive Hull (p : Fog) (D : (X → ℂ) → Prop) : (X → ℂ) → Prop
  | zero : Hull p D 0
  | basic {f : _} (hf : D f) : Hull p D f
  | add {f g : _} (hf : Hull p D f) (hg : Hull p D g) : Hull p D (f+g)
  | smul {f : _} {a : _} (hf : Hull p D f) (ha : p.B 0 a) : Hull p D (a • f)

namespace Hull

theorem trans (hf : Hull p D f) (step : ∀ {a}, D a → Hull p E a) : Hull p E f := by
  induction hf with
  | zero => exact .zero
  | basic h => exact step h
  | add _ _ i j => exact .add i j
  | smul _ h i => exact .smul i h

theorem mono (hf : Hull p D f) (step : ∀ {a}, D a → E a) : Hull p E f :=
  hf.trans fun h => .basic (step h)

theorem mul_left (hf : Hull p D f) (step : ∀ {a}, D a → Hull p E (a*g)) :
    Hull p E (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | basic h => exact step h
  | add _ _ i j => rw [add_mul]; exact i.add j
  | smul _ h i => rw [smul_mul_assoc]; exact i.smul h

theorem mul_right (hg : Hull p D g) (step : ∀ {a}, D a → Hull p E (f*a)) :
    Hull p E (f*g) := by
  rw [mul_comm]
  refine hg.mul_left fun {_} ha => ?_
  rw [mul_comm]
  exact step ha

theorem mul {U} (hf : Hull p D f) (hg : Hull p E g)
    (step : ∀ {a b}, D a → E b → Hull p U (a*b)) : Hull p U (f*g) :=
  hf.mul_left fun ha => hg.mul_right (step ha)

theorem bound {i} (hf : Hull p D f) {x} (step : ∀ {a}, D a → p.B i (a x)) : p.B i (f x) := by
  induction hf with
  | zero => exact p.b0 _
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact h.lmul j

variable {R : Type*} [AddCommMonoid R] [Preorder R] [CanonicallyOrderedAdd R] [IsOrderedAddMonoid R]

theorem pull (hf : Hull p D f) (k : Y → X) {U}
    (step : ∀ {a}, D a → Hull p U (a ∘ k)) : Hull p U (f ∘ k) := by
  induction hf with
  | zero => exact Hull.zero
  | basic h => exact step h
  | add _ _ i j => exact i.add j
  | smul _ h i => exact i.smul h

theorem decode (hf : Hull p D f) [Fintype Y] (k : Y → X → ℂ)
    (step : ∀ {a}, D a → ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ a = ∑ y, c y • k y) :
    ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y := by
  induction hf with
  | zero => exact ⟨0,fun _ => p.b0 _, by simp⟩
  | basic h => exact step h
  | add _ _ i j =>
    obtain ⟨a,ha,rfl⟩ := i
    obtain ⟨b,hb,rfl⟩ := j
    exact ⟨a+b,fun y => (ha y).add (hb y), by simp [add_smul,Finset.sum_add_distrib]⟩
  | @smul _ b _ hb i =>
    obtain ⟨a, ha,rfl⟩ := i
    exact ⟨fun y => b*a y,fun y => hb.lmul (ha y), by simp [Finset.smul_sum,mul_smul]⟩

theorem decode' (hf : Hull p D f) [Fintype Y] (k : Y → X → ℂ)
    (step : ∀ {a}, D a → ∃ y, k y = a) :
    ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y := by
  classical
  refine hf.decode k fun {a} ha => ?_
  obtain ⟨z,rfl⟩ := step ha
  refine ⟨fun y => if y=z then 1 else 0, fun y => ?_, ?_⟩
  · dsimp
    split
    · exact p.b1
    · exact p.b0 _
  · simp [ite_smul]

end Hull

def Through (p : Fog) (i : ℤ) (D : (X → ℂ) → Prop) (f : X → ℂ) : Prop :=
  ∃ g, Hull p D g ∧ ∀ x, p.Same i (f x) (g x)

variable {i j : ℤ}

theorem Hull.through (hf : Hull p D f) : Through p i D f := ⟨_, hf, fun _ => .refl _⟩

namespace Through

theorem zero : Through p i D 0 := Hull.zero.through

theorem tiny (h : ∀ x, p.B i (f x)) : Through p i D f :=
  ⟨_, Hull.zero, fun x => .from (h x) (p.b0 _)⟩

theorem near (hf : Through p i D f) (h : ∀ x, p.Same i (g x) (f x)) : Through p i D g :=
  let ⟨_,k,hf⟩ := hf
  ⟨_, k,fun x => (h x).trans (hf x)⟩

theorem add (hf : Through p i D f) (hg : Through p i D g) : Through p i D (f+g) :=
  let ⟨_,h,hf⟩ := hf
  let ⟨_,k,hg⟩ := hg
  ⟨_, h.add k,fun x => (hf x).add (hg x)⟩

theorem smul {a} (hf : Through p i D f) (ha : p.B 0 a) : Through p i D (a • f) :=
  let ⟨_,h,hf⟩ := hf
  ⟨_, h.smul ha,fun x => ha.same (hf x)⟩

theorem trans (hf : Through p i D f) (step : ∀ {a}, D a → Through p i E a) :
    Through p i E f := by
  obtain ⟨g,h,k⟩ := hf
  refine near ?_ k
  clear k
  induction h with
  | zero => exact zero
  | basic h => exact step h
  | add _ _ u v => exact u.add v
  | smul _ h u => exact u.smul h

end Through
end OAI.NumberTheory.RankCircuits.Crystal
