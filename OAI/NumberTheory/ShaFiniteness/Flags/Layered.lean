/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Testing an inequality on indicators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y]

/-- A function on flags that is recovered from its values on indicators
by layer integration. -/
def Layered (f : X → ℝ) : Prop :=
  ∀ x, Integrable (layer (fun U => f (ind U)) x) ∧
    (∫ t, layer (fun U => f (ind U)) x t) = f x

namespace Layered

variable {f g : X → ℝ}

theorem le (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t))) :
    f x ≤ g x := by
  rw [← (hf x).2, ← (hg x).2]
  apply integral_mono (hf x).1 (hg x).1
  intro t
  rw [layer, layer, ht]
  exact sub_le_sub (h t) le_rfl

theorem zero : Layered (fun _ : X => 0) := by
  intro x
  rw [show layer (fun _ => 0) x = 0 from funext fun _ => by simp [layer]]
  simp

theorem add (hf : Layered f) (hg : Layered g) : Layered (fun x => f x + g x) := by
  intro x
  have e : layer (fun U => f (ind U) + g (ind U)) x =
      (fun t => layer (fun U => f (ind U)) x t + layer (fun U => g (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.add (hg x).1, by rw [integral_add (hf x).1 (hg x).1, (hf x).2, (hg x).2]⟩

theorem const_mul (hf : Layered f) (c : ℝ) : Layered (fun x => c * f x) := by
  intro x
  have e : layer (fun U => c * f (ind U)) x =
      (fun t => c * layer (fun U => f (ind U)) x t) := by
    funext t
    unfold layer
    split <;> ring
  rw [e]
  exact ⟨(hf x).1.const_mul _, by rw [integral_const_mul, (hf x).2]⟩

theorem sub (hf : Layered f) (hg : Layered g) : Layered (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

theorem pair_left (y : X) : Layered (fun x => pair x y) :=
  fun x => ⟨integrable_layer_pair x y, integral_layer_pair x y⟩

theorem len : Layered (fun x : X => len x) := by
  simpa only [pair_anchor, one_mul] using (pair_left (anchor 1 : X))

end Layered
end OAI.NumberTheory.ShaFiniteness
