/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.NumberTheory.RankCircuits.Spectral.Codes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X I J : Type*}

/-- Moment span of a family. -/
def cards (f : I → X → ℂ) := Submodule.span ℂ (Set.range f)

variable {f : I → X → ℂ}

theorem cards_le {U : Submodule ℂ (X → ℂ)} :
    cards f ≤ U ↔ ∀ i, f i ∈ U := by simp [cards, Submodule.span_le, Set.range_subset_iff]

theorem mem_cards (f : I → X → ℂ) (i) : f i ∈ cards f :=
  Submodule.subset_span (Set.mem_range_self _)

theorem cards_mul (f : I → X → ℂ) (g : J → X → ℂ) :
    cards f * cards g = cards (fun p : I × J => f p.1 * g p.2) := by
  unfold cards
  rw [Submodule.span_mul_span]
  congr 1
  ext
  rw [Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨(i,j), rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩

theorem cards_prod [Fintype I] {J : I → Type*} (f : (i : I) → J i → X → ℂ) :
    ∏ i, cards (f i) = cards (fun s : (i : I) → J i => ∏ i, f i (s i)) := by
  unfold cards
  rw [Submodule.prod_span]
  congr 1
  ext
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨g,hg,rfl⟩
    choose s hs using fun i => hg (Finset.mem_univ i)
    exact ⟨s, Finset.prod_congr rfl (fun i _ => hs i)⟩
  · rintro ⟨s,rfl⟩
    exact ⟨fun i => f i (s i), fun {_} _ => ⟨_,rfl⟩, rfl⟩

theorem cell_cards (u : X → ℂ) :
    cell u = cards (fun b : Bool => if b then u else 1) := by
  unfold cell cards
  congr 1
  ext
  simp [eq_comm]

theorem mem_cards_iff [Fintype I] {u} :
    u ∈ cards f ↔ ∃ c : I → ℂ, ∀ x, u x = ∑ i, c i * f i x := by
  simp [cards, Submodule.mem_span_range_iff_exists_fun, funext_iff,
    Finset.sum_apply, eq_comm]

theorem cell_pow_le (u : X → ℂ) (n : ℕ) :
    cell u ^ n ≤ cards (fun i : Fin (n+1) => u ^ i.val) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using mem_cards (fun i : Fin 1 => u ^ i.val) 0
  | succ n ih =>
    let f := fun i : Fin (n+2) => u ^ i.val
    rw [pow_succ]
    refine (mul_le_mul_left ih _).trans ?_
    rw [cell_cards, cards_mul, cards_le]
    rintro ⟨i,_|_⟩
    · simpa [f] using mem_cards f i.castSucc
    · simpa [f, pow_succ] using mem_cards f i.succ

abbrev PairBound (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val ≤ n}

end OAI.NumberTheory.RankCircuits.Spectral
