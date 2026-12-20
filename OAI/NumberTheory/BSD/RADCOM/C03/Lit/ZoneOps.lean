/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zone

/-! # Bills: restriction to zones -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {r q : RP} {S T : Zone r}

namespace Zone

lemma bill_le (S : Zone r) : S.bill ≤ Bill.atRP r :=
  (bill_mono (show S ≤ ⊤ from le_top)).trans_eq bill_top

lemma bill_compl (S : Zone r) : Sᶜ.bill = Bill.atRP r - S.bill := by
  rw [eq_sub_iff_add_eq, ← bill_sup_disjoint disjoint_compl_left,
    sup_comm, sup_compl_eq_top, bill_top]

lemma weight_val (S T : Zone r) :
    (S ⊓ T).weight + (S ⊔ T).weight = S.weight + T.weight := by
  simp only [weight, bill_inf, bill_sup, ← Bill.deg_add, inf_add_sup]

lemma weight_compl (S : Zone r) : Sᶜ.weight = 1 - S.weight := by
  simp only [weight, bill_compl, Bill.deg_sub, Bill.deg_atRP]

end Zone

namespace Bill

def restrict (a : Bill) (S : Zone r) : Bill :=
  zip (· * ·) (by simp) a S.bill

lemma restrict_mul (a : Bill) (S : Zone r) (v : Abs q) :
    a.restrict S v = a v * S.bill v := rfl

open Classical in
lemma restrict_apply (a : Bill) (S : Zone r) (v : Abs q) :
    a.restrict S v = if S.Has v then a v else 0 := by
  simp [restrict_mul, Zone.bill_apply]

lemma restrict_away (a : Bill) (S : Zone r) (v : Abs q) (h : q ≠ r) :
    a.restrict S v = 0 := by simp only [restrict_mul, Zone.bill_away S v h, mul_zero]

lemma Over.restrict {a : Bill} {g : Ground} (ha : a.Over g) (hs : S.Over g) :
    (a.restrict S).Over g :=
  fun _ _ _ e => congrArg₂ (· * ·) (ha e) (hs.bill e)

lemma restrict_le_self {a : Bill} (h : 0 ≤ a) (S : Zone r) : a.restrict S ≤ a := by
  intro q v
  rw [restrict_apply]
  split
  · exact le_rfl
  · exact h v

end Bill
end OAI.NumberTheory.BSD.RADCOM
