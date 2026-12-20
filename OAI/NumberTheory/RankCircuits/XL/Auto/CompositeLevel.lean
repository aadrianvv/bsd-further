/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Composite
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical

/-!
# Composite operators on spherical vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  {q : Primes} {n : ℕ} {x : X}

lemma HecN_mem (W : AddSubgroup X) (hx : x ∈ W)
    (h : ∀ q : Primes, q.val ∣ n → ∀ y ∈ W, Hec q y ∈ W) :
    HecN n x ∈ W := by
  induction n using Euler.induction with
  | zero => simp
  | one => simpa
  | step q n _ i j =>
    rw [HecN_prime_mul]
    apply W.sub_mem
    · exact h q (dvd_mul_right ..) _ (i fun p d => h p (dvd_mul_of_dvd_right d _))
    · split
      · next e =>
          exact W.nsmul_mem (j e (fun p d =>
            h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))) _
      · exact W.zero_mem

lemma Sph.hecN (h : Sph q x) (n : ℕ) : Sph q (HecN n x) := by
  apply HecN_mem (stableGroup X q ⊤) h
  intro p _ y hy
  rcases eq_or_ne q p with rfl|ne
  · exact Sph.hec hy
  exact Stable.Hec_away hy ne

end OAI.NumberTheory.RankCircuits.XL.Auto
