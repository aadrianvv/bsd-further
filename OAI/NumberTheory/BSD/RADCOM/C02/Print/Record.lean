/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare

/-!
# Record points and controlled permutations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T Stamp Layout Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1} {u : Ultrafilter I}

theorem record_rel {R : Type} [Finite R] (v : Plane) (s : ℝ) (p : Plane) (x y : R) :
    (record K R v s).view.rel p x y ↔ (p = 0 ∨ p = v → x = y) :=
  or_imp.symm

theorem record_T {R : Type} [Finite R] [d : DecidableEq R] (v : Plane) (s : ℝ) (x y : R) :
    (record K R v s).T x y = if x = y then 1 else 0 := by
  cases Subsingleton.elim d (Classical.typeDecidableEq R)
  exact Matrix.one_apply

theorem Near.record {A : I → Type} [∀ i, Finite (A i)]
    {v : I → Plane} (hv : Tendsto v u (𝓝 0)) (s : I → ℝ) :
    Near u (fun i => Print.record K (A i) (v i) (s i)) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with i hi p ⟨x, y, h⟩
  rw [record_rel] at h
  rcases (Classical.not_imp.mp h).1 with rfl | rfl
  · simpa using hε.le
  · simpa using hi.le

namespace Printer

variable [Nonempty I] {τ : Type} [CharZero K] {S : Setup K I} {D : Decor τ}
variable (F : Printer S D) [F.Ink] {A B : Rows I}

variable {v : I → Plane}

theorem perm_tape (hv : Tendsto v S.u (𝓝 0)) (s) (g : A.Gate B) :
    F.perm g (F.tape A v s) = F.tape B v s := by
  unfold tape
  rw [← Ink.deck_perm _ (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨(g i).symm, ?_, fun _ => rfl, ?_⟩)
  · intro z x y
    change _ ↔ (record K (A i) (v i) (s i)).view.rel _ _ _
    rw [record_rel, record_rel]
    exact imp_congr_right fun _ => (g i).symm.injective.eq_iff.symm
  · intro x y
    change _ = (record K (A i) _ _).T _ _
    simp only [record_T]
    exact if_congr (g i).symm.injective.eq_iff.symm rfl rfl


theorem prod_tape (hv : Tendsto v S.u (𝓝 0)) (s t) :
    F.prod (F.tape A v s) (F.tape B v t) = F.tape (A.prod B) v (s + t) := by
  unfold tape
  rw [← Ink.deck_prod (.record hv _) (.record hv _)]
  symm
  refine F.deck_iso (.record hv _) (.of_forall fun i =>
    ⟨Equiv.refl _, ?_, fun _ => ?_, ?_⟩)
  · rintro p ⟨a, b⟩ ⟨c, d⟩
    change _ ↔ (record K _ (v i) (s i)).view.rel p a c ∧
      (record K _ (v i) (t i)).view.rel p b d
    rw [record_rel, record_rel, record_rel, Prod.mk.injEq, imp_and]
  · change 0 + (s i + t i) = (0 + s i) + (0 + t i)
    simp
  · rintro ⟨a, b⟩ ⟨c, d⟩
    change _ = (record K _ _ _).T a c * (record K _ _ _).T b d
    simp [record_T, ite_and]
    split_ifs <;> rfl

open OAI.NumberTheory.HeckeWeil.G
variable [F.Core]

end Printer
end OAI.NumberTheory.BSD.RADCOM.Print
