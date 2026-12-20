/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Number
public import OAI.NumberTheory.RankCircuits.EC.Model

/-!
# Points over subfields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {E : Geo} {K L : Amb} {P : Pt}

lemma mem_defined :
    P ∈ Defined E K ↔ E.T.x P ∈ K ∧ E.T.y P ∈ K := by
  rw [mem_iff_fixed, mem_iff_fixed]
  constructor
  · intro h
    exact ⟨fun g hg => by rw [← E.auto_x, h g hg],
      fun g hg => by rw [← E.auto_y, h g hg]⟩
  · rintro ⟨hx,hy⟩ g hg
    exact (E.auto_congr (h := 1) (hx g hg) (hy g hg)).trans (E.auto_one P)

lemma exists_defined (hP : P ∈ Algebraic E) :
    ∃ K : Amb, NumberField K ∧ P ∈ Defined E K := by
  obtain ⟨hx,hy⟩ := mem_defined.mp hP
  obtain ⟨K,hK,hxK⟩ := exists_numberField hx
  obtain ⟨L,hL,hyL⟩ := exists_numberField hy
  exact ⟨K ⊔ L,inferInstance,mem_defined.mpr ⟨(le_sup_left : K ≤ K ⊔ L) hxK,
    (le_sup_right : L ≤ K ⊔ L) hyL⟩⟩

lemma algebraic_of_finite_orbit {s : Set Pt} (hs : s.Finite)
    (h : ∀ g, Fixes g alg → E.auto g P ∈ s) :
    P ∈ Algebraic E := by
  rw [Algebraic, mem_defined]
  exact ⟨mem_alg_of_finite_orbit (hs.image E.T.x) fun g hg => ⟨_, h g hg, E.auto_x ..⟩,
    mem_alg_of_finite_orbit (hs.image E.T.y) fun g hg => ⟨_, h g hg, E.auto_y ..⟩⟩

lemma nsmul_mem_algebraic (n : ℕ) [NeZero n] :
    n • P ∈ Algebraic E ↔ P ∈ Algebraic E := by
  refine ⟨fun h => ?_, fun h => (Algebraic E).nsmul_mem h n⟩
  apply algebraic_of_finite_orbit (Set.finite_range (fun x : Grid n => x.val + P))
  exact fun g hg => ⟨⟨E.auto g P - P,
    mem_grid.mpr (by rw [smul_sub, ← map_nsmul, h g hg, sub_self])⟩, sub_add_cancel ..⟩

end OAI.NumberTheory.ShaFiniteness
