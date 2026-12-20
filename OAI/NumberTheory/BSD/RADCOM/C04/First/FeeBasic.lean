/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost

/-!
# Fee inequalities
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Filter Tape OAI.NumberTheory.HeckeWeil.AR

variable [AngleAPI.{1,0}] {ι : Type} (U : Ultrafilter ι) {T : ι → First}
variable {d e : ∀ i, Dim (T i).M} {w u : ℝ}

lemma fee_bot :
    fee U T (fun i => (⊥ : (T i).L (d i) w)) = 0 :=
  nonpos_iff_eq_zero.mp (fee_le_of_tendsto tendsto_const_nhds
    (.of_forall fun _ => (Arith.eht_bot _).le))

lemma fee_top :
    fee U T (fun i => (⊤ : (T i).L (d i) w)) = 0 :=
  nonpos_iff_eq_zero.mp (fee_le_of_tendsto tendsto_const_nhds
    (.of_forall fun _ => (Arith.eht_top _).le))

section
variable (x x' : ∀ i, (T i).L (d i) w)

lemma fee_submod :
    fee U T (fun i => x i ⊓ x' i) + fee U T (fun i => x i ⊔ x' i) ≤
      fee U T x + fee U T x' :=
  fee_pay U (fun _ => {
    map := id, comap := id, gap_map := fun _ _ => rfl,
    pay := Arith.eht_submod _}) x x'

lemma fee_sup_le : fee U T (fun i => x i ⊔ x' i) ≤ fee U T x + fee U T x' :=
  le_add_self.trans (fee_submod U x x')

end

variable (r : ∀ i, Arrow ((T i).arith (d i) w) ((T i).arith (e i) u))
variable (x : ∀ i, (T i).L (d i) w) (y : ∀ i, (T i).L (e i) u)

lemma fee_pay_map :
    fee U T (fun i => x i ⊓ (r i).ker) + fee U T (fun i => (r i).map (x i)) ≤ fee U T x := by
  simpa only [Pull.ker, sup_bot_eq, fee_bot, add_zero] using
    fee_pay U (fun i => (r i).toPaid) x (fun _ => ⊥)

lemma fee_map_le : fee U T (fun i => (r i).map (x i)) ≤ fee U T x :=
  le_add_self.trans (fee_pay_map U r x)

lemma fee_comap_le : fee U T (fun i => (r i).comap (y i)) ≤ fee U T y := by
  have := fee_pay U (fun i => (r i).toPaid) (fun _ => ⊤) y
  simp only [top_inf_eq, fee_top, zero_add] at this
  exact le_self_add.trans this

lemma fee_map (h : ∀ᶠ i in U, (r i).Mono) :
    fee U T (fun i => (r i).map (x i)) = fee U T x := by
  refine le_antisymm (fee_map_le U r x) (le_trans ?_ (fee_comap_le U r _))
  exact (fee_congr (h.mono fun _ hi => (hi.comap_map _).symm)).le

end OAI.NumberTheory.BSD.RADCOM.First
