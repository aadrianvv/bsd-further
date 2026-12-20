/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

@[expose] public section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm

scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩

scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective

scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))

scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _

end Algebra

/-! ## Lower bounds on the order -/

/-- `x.HasOrder n` (when `x` has type `R⸨X⸩`): `x` has order **at least** `n`. -/
def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop

variable {x : R⸨X⸩} {m n : ℤ}

lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]

lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h

lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, ite_eq_left hi]

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  refine isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ (AddGroup.isAddUnit _)
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isUnit_of_subsingleton _
  have h : x ≠ 0 := fun e => hu.ne_zero (by simp [e])
  have hm := (order_le_of_coeff_ne_zero hu.ne_zero).antisymm ((hasOrder_iff_of_ne_zero h).mp hx)
  rwa [leadingCoeff_eq, hm]

/-! ## Coefficient maps -/

variable (f : R →+* S)

/-- Coefficient ring hom. -/
def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl

@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..

@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl

variable {f}

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    classical
    choose a ha using h
    refine ⟨⟨fun i => if y.coeff i = 0 then 0 else a i, y.isPWO_support.mono ?_⟩, ?_⟩
    · exact fun i hi e => hi (ite_eq_left e)
    · ext i
      change f (if y.coeff i = 0 then 0 else a i) = y.coeff i
      split_ifs with h <;> simp [h, ha]

/-! ## Expansion `X ↦ X^e` -/

/-- Substitute `X ↦ X^e`. -/
def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))

variable (e : ℕ+)

@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff

lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  exact HahnSeries.embDomain_of_notMem_range fun ⟨j, h⟩ => hi ⟨j, h.symm⟩

lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›

@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]

/-! ## Rescaling `X ↦ u * X` -/

namespace RescaleAux

def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  ⟨fun i => ↑(u ^ i) * x.coeff i, x.isPWO_support.mono fun _ h => right_ne_zero_of_mul h⟩

lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

lemma support_aux (u : Rˣ) (x : R⸨X⸩) : (aux u x).support = x.support := by
  ext i
  simp only [mem_support, coeff_aux, ne_eq, Units.mul_right_eq_zero]

lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]

end RescaleAux

open RescaleAux in
/-- Substitute `X ↦ u * X` for a unit `u`. -/
def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    ext i
    rw [coeff_aux, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp only [Finset.mem_antidiagonal, support_aux])
      fun j hj => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j.1), ← Units.val_mul, ← zpow_add,
      (Finset.mem_antidiagonal.mp hj).2.2]

variable (u : Rˣ)

@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

end LaurentSeries
