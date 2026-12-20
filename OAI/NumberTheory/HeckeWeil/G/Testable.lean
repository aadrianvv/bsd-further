/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Minimal tests -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Bare

variable (S : Bare ν)

/-- Generics obtained by operations on the anchors. -/
inductive Testable : ∀ {A}, S.X A → Prop
  | anchor (A) (t : ℝ) : Testable (AR.anchor t : S.X A)
  | act {A B} (g : A ⟶ᵍ B) {m : S.X A} (hm : Testable m) : Testable (g ▷ᵍ m)
  | ten {A B} {m : S.X A} {n : S.X B} (hm : Testable m) (hn : Testable n) :
      Testable (m ⊗ᵍ n)
  | stack {A} (I : Slots) {m : I → S.X A} (hm : ∀ i, Testable (m i)) :
      Testable (G.stack I m)
  | mix {A} (I : Slots) (g : I.GLQ) {m : S.X (S.F.copy I ▣ A)} (hm : Testable m) :
      Testable (G.mix I g m)

/-- Minimal tests. -/
def tests : Tests S where
  must := ∅
  test m z := S.Testable m ∧ z = fun v => S.R v m
  aligned h v _ := congrFun h.2 v
  centered := by rintro _ _ _ ⟨-, rfl⟩ v; exact S.centered_R ..
  anchor A t := ⟨.anchor A t, funext fun _ => (S.R_anchor ..).symm⟩
  act := by
    rintro _ _ _ _ g ⟨hm, rfl⟩
    exact ⟨.act g hm, funext fun _ => (S.R_act ..).symm⟩
  ten := by
    rintro _ _ _ _ _ _ ⟨hm, rfl⟩ ⟨hn, rfl⟩
    exact ⟨.ten hm hn, funext fun _ => (S.R_ten ..).symm⟩
  stack I m z h := by
    obtain rfl := funext fun i => (h i).2
    exact ⟨.stack I (fun i => (h i).1), funext fun _ => (S.R_stack ..).symm⟩
  mix := by
    rintro _ I g _ _ ⟨hm, rfl⟩
    exact ⟨.mix I g hm, funext fun _ => (S.R_mix ..).symm⟩

variable {S} {A : S.F} {m : S.X A}

lemma Testable.zero : S.Testable (S.X.o A) := (S.tests.zero A).1

lemma Testable.height {h : HeightFn S} (hm : S.Testable m) (hh : IsHeight S h) :
    h m = 0 := by
  induction hm with
  | anchor => exact hh.arith.anchor _
  | act _ _ ih => rw [hh.h_act, ih]
  | ten _ _ ih ik => rw [hh.h_ten, ih, ik, zero_add]
  | stack _ _ ih => simp [hh.h_stack, ih]
  | mix _ _ _ ih => rw [hh.h_mix, ih]

end Bare

end OAI.NumberTheory.HeckeWeil.G
