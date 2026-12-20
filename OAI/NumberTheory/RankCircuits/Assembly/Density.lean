/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Route

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Square Window

/-- Mean inverse frequency under log measure. -/
@[internal] def density (I : HB) := (I.a⁻¹ - I.b⁻¹) / I.ell

lemma density_mul (I : HB) :
    density I * I.ell = I.a⁻¹ - I.b⁻¹ :=
  div_mul_cancel₀ _ I.ell_pos.ne'

lemma density_bounds (I : HB) :
    0 < density I ∧ I.a * density I ≤ 1 ∧ 1 ≤ I.b * density I := by
  standardize
  have h := log_le_sub_one_of_pos (div_pos I.pos' I.pos)
  have t := one_sub_inv_le_log_of_pos (div_pos I.pos' I.pos)
  exact ⟨div_pos I.mu_pos I.ell_pos, by
    rw [← mul_div_assoc,div_le_one I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos.ne']
    rw [inv_div,div_eq_mul_inv I.a] at t
    exact t, by
    rw [← mul_div_assoc,one_le_div I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos'.ne']
    rw [← div_eq_mul_inv]
    exact h⟩


namespace Strip
variable (q : Strip) (D : Dial)

lemma arc_sum_density :
    hsum (fun a => density (q.arc D a) * (q.arc D a).ell) = std q.invWidth := by
  simp_rw [density_mul,arc,Mesh.arc,fence.a (q.mesh D).short.1,fence.b (q.mesh D).short.1]
  have hn := (q.mesh D).npos
  standardize with hn
  rw [FMeasure.eval_count]
  rename_i n
  let f (i : ℕ) := (exp (i * (q.ℓ/n) + q.x))⁻¹
  convert! (Fin.sum_univ_eq_sum_range _ n).trans (Finset.sum_range_sub' f n) using 1
  · refine Finset.sum_congr (by ext;simp) (fun i _ => ?_)
    simp [f,add_mul,add_right_comm]
  · simp [invWidth,s,f,mul_div_cancel₀ _ hn.ne',add_comm]
