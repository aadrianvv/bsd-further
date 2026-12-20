/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud
import OAI.NumberTheory.RankCircuits.XL.Classic.Score
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes

/-! Bud lemmas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter North UpperHalfPlane CongruenceSubgroup
variable {p : Nat.Primes} {M N r : ℕ} {t : Nat.Primes → ℤ_[p]}

theorem Atlas.StrongAt.step {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) (r : ℕ) :
    Step p N r t := by
  obtain ⟨f,hs,_⟩ := h.cusp
  let g : ModularForm (Gamma0 N) 2 := f
  let : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨u, hu, _⟩ := Tone.ofForm
    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans (Gamma1_in_Gamma0 N)) g
  have hn (n : ℕ) : heard p g n = A.coeff n := by
    have hs' : Score u.val _ := hu.symm ▸ hs
    rw [heard, ← hu, congrFun (Tone.unique_notes hs') n, map_intCast]
  have hp : 0 ≤ (p : ℝ)⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  refine ⟨g, ?_, ?_⟩
  · rw [hn, coeff_one, Int.cast_one, sub_self, norm_zero]; exact hp
  obtain ⟨B, hb⟩ := large_iff.mp (A.often.and ht)
  refine ⟨B, fun q hq n _ _ => ?_⟩
  suffices heard p g (q.val*n) + (if q.val ∣ n then (q : QL p) * heard p g (n/q.val) else 0)
      = t q • heard p g n by rw [this, sub_self, norm_zero]; exact hp
  obtain ⟨hg,he⟩ := hb q hq
  rw [he, Algebra.smul_def, map_intCast, hn, hn, hn, coeff_rec, det, ite_eq_left hg]
  split <;> push_cast <;> ring

theorem Atlas.StrongAt.bud {A : Atlas} (h : A.StrongAt N)
    (ht : ∀ᶠ q in cofinite, t q = A.trace q) :
    Bud p N t :=
  fun r => ⟨0, by simpa using h.step ht r⟩

end OAI.NumberTheory.RankCircuits.XL.Classic
