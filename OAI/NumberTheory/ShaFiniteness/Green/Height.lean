/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.ShaFiniteness.Green.Asum

/-!
# Canonical height and its properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

lemma cofinite_good (E : Geo) : ∀ᶠ p in cofinite, E.Good p := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5+(4*E.a^3+27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val ≤ _ at hp
  exact ⟨by omega,fun h => by have := Int.natAbs_le_of_dvd_ne_zero h E.disc; omega⟩

lemma slack_wact (E : Geo) (w g) : E.slack (wact w g) = E.slack w := by
  cases w <;> rfl

lemma WFinite.log_slack (E : Geo) : WFinite (fun w => log (E.slack w)) := by
  refine ⟨⟨⊥, inferInstance, over_iff.mpr fun w g _ => congrArg log (slack_wact ..)⟩, ?_⟩
  filter_upwards [cofinite_good E] with p hp e
  rw [E.slack_good e hp,log_one]

variable {E : Geo} {P Q : Pt}

lemma cofinite_green (h : P ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, green E (.fin e) P = 1 := by
  filter_upwards [cofinite_good E, cofinite_v_le_one (mem_defined.mp h).1] with p hp h' e
  mist only [green_xy E (.fin e) P, E.slack_good e hp, h' e]

lemma WFinite.log_green (h : P ∈ Algebraic E) :
    WFinite (fun w => log (green E w P)) := by
  obtain ⟨K,_,hK⟩ := exists_defined h
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg log (over_green hK h)⟩, ?_⟩
  filter_upwards [cofinite_green h] with p hp e
  rw [hp e, log_one]

lemma height_parallelogram (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) + height E (P-Q) = 2 * (height E P + height E Q) := by
  unfold height
  have h := asum_congr (fun w => log_green_chord E w P Q)
  rw [asum_add,asum_add,asum_const_mul,asum_add,asum_log_v (chord_mem E hp hq)] at h
  linarith

lemma quadratic_height (E : Geo) : Quadratic (fun P : Algebraic E => height E P) :=
  fun x y => height_parallelogram x.property y.property

lemma height_nonneg (hp : P ∈ Algebraic E) : 0 ≤ height E P := by
  have hq : Quadratic (fun P : Algebraic E => -height E P) :=
    fun x y => by linarith [quadratic_height E x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [height, neg_neg]
    exact asum_mono (.log_green x.property) (.log_slack E) fun _ =>
      log_le_log (green_pos ..) (green_le ..)) ⟨P,hp⟩

@[simp] lemma height_zero (E : Geo) : height E 0 = 0 := (quadratic_height E).zero

@[simp] lemma height_neg (E : Geo) (P) : height E (-P) = height E P := by
  simp [height]

lemma height_auto (g : AutC) (hp : P ∈ Algebraic E) :
    height E (E.auto g P) = height E P := by
  unfold height
  simp_rw [← green_wact]
  rw [asum_wact (.log_green hp) g]

end OAI.NumberTheory.ShaFiniteness
