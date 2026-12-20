/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank: sparse.

public import OAI.NumberTheory.RankCircuits.Polygon.Path

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA
open Arena.Pt
variable {g : Scale} {A : Arena g} {V : A.Obj}

theorem discount {f : ℕˢ → g.R} (hf : Legal f)
    {n : ℕˢ} (hn : g.Mod n) {c : g.R} (hc : 0 ≤ c) (h1 : c < 1)
    (z : f 0 ≤ 0)
    (h : ∀ i < n, f (i+1) ≤ c * f i) : f n ≤ 0 := by
  obtain ⟨i,hi,m⟩ := Polygon.max_exists hf hn
  suffices f i ≤ 0 from (m n le_rfl).trans this
  by_cases iz : i = 0
  · rwa [iz]
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := by standardize with iz; exact ⟨i-1,by omega⟩
  have lj : j < n := by standardize with hi; omega
  cash only [m j lj.le, h j lj, hc,h1]

theorem attenuation_bound {f : ℕˢ → g.R} (hf : Legal f)
    {n : ℕˢ} (hn : g.Mod n) (r : ℝˢ) (pr : 0 ≤ r) (ur : r ≤ 1) (h1 : g.res r < 1)
    (h : ∀ i < n, f (i+1) ≤ g.res r * f i) :
    f n ≤ g.res (r ^ n) * f 0 := by
  have mod (i : ℕˢ) : g.Mod (r ^ i) := by
    have : 0 ≤ r^i ∧ r^i ≤ 1 := by
      standardize with pr ur
      exact ⟨pow_nonneg pr _, pow_le_one₀ pr ur⟩
    trop

  apply sub_nonpos.mp
  change f n - g.res' _ (mod n) * f 0 ≤ 0
  refine discount (f := fun i => f i - g.res' _ (mod i) * f 0)
    (by legal) hn (by rtrop) h1 ?_ ?_
  · unfold Scale.res'
    rw [show r ^ (0:ℕˢ) = 1 by standardize; simp, Scale.res_one]
    cash
  · intro i hi
    unfold Scale.res'
    rw [show r ^ (i+1) = r^i*r by standardize; exact pow_succ .., Scale.res_mul (mod i) (by trop)]
    cash only [h i hi]

end OAI.NumberTheory.RankCircuits.Ramp
