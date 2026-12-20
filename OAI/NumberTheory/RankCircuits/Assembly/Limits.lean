/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Cash.Field

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

variable {g : Scale} {x y : g.R} {a b : ℝ}

namespace Capped

open St

/-- Settle two residual goals, in g.R then ℝ. -/
lemma settle (h : Capped x a) (k : y ≤ₐ[2] x) (l : a ≤ b) : Capped y b :=
  (h.down k).mono l

lemma twice (h : Capped x a) : Capped (2*x) (2*a) :=
  h.mul (HasSt.ofNat 2) (by norm_num)

lemma both (h : Capped x a) (k : Capped y b)
    (xy : 0 ≤ x ∧ 0 ≤ y := by first | constructor <;> cash | trop) :
    Capped (x*y) (a*b) := by
  have p := has_sts (by trop : x ≼ 1)
  apply (k.mul p xy.1).mono
  gcongr
  · exact (k.down (.of_le xy.2)).nonneg
  · exact h.back p

lemma root (hp : 0 ≤ a) (h : Capped (x^2) (a^2)) : Capped x a := by
  have p := has_sts (by trop : x ≼ 1)
  exact (st p).mono (by cash [h.back (p.pow 2)])

/-- Renormalized cost comparison at a moderate scale. -/
lemma refineScale {s t : g.R} (ht : 0 < t) (u : t⁻¹ ≼ₐ[s] 1)
    (h : Capped (x/t) a) (k : y ≤ₐ[s] x) : Capped (y/t) a := by
  apply h.down
  rw [div_eq_inv_mul,div_eq_inv_mul]
  have := k.mul_left_nonneg (inv_pos.mpr ht).le u
  trop
