/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
public import Mathlib.Tactic.Ring

/-! The coefficients of the Euler data and cutoff; recurrence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

variable {B m n : ℕ}

theorem Rough.mono {B' : ℕ} (h : Rough B n) (hb : B' ≤ B) : Rough B' n :=
  fun q hq => hb.trans_lt (h q hq)

theorem Rough.dvd (h : Rough B n) (hd : m ∣ n) : Rough B m :=
  fun q hq => h q (hq.trans hd)

theorem Rough.mul (hm : Rough B m) (hn : Rough B n) : Rough B (m*n) :=
  fun q hq => (q.2.dvd_mul.mp hq).elim (hm q) (hn q)

theorem rough_mul : Rough B (m*n) ↔ Rough B m ∧ Rough B n :=
  ⟨fun h => ⟨h.dvd (dvd_mul_right ..), h.dvd (dvd_mul_left ..)⟩,
    fun h => h.1.mul h.2⟩

theorem rough_prime (q : Nat.Primes) : Rough B q.val ↔ B < q.val :=
  ⟨fun h => h _ (dvd_refl q.val),
    fun h ℓ hd => (Nat.prime_dvd_prime_iff_eq ℓ.2 q.2).mp hd ▸ h⟩

theorem rough_one (B : ℕ) : Rough B 1 :=
  fun q hd => (q.2.not_dvd_one hd).elim

theorem rough_all (n) : Rough 0 n := fun q _ => q.2.pos

theorem Rough.div (h : Rough B n) (hd : m ∣ n) : Rough B (n/m) :=
  h.dvd (Nat.div_dvd_of_dvd hd)

theorem rough_div_iff {q : Nat.Primes} (hq : B < q.val) (hd : q.val ∣ n) :
    Rough B (n/q.val) ↔ Rough B n :=
  ⟨fun h => Nat.mul_div_cancel' hd ▸ ((rough_prime q).2 hq).mul h, fun h => h.div hd⟩

/-- Convenience induction following the Hecke recurrence. -/
theorem rough_rec {P : ℕ → Prop} (base : P 1)
    (step : ∀ (q : Nat.Primes), B < q.val → ∀ m : ℕ, 0 < m → Rough B m → P m →
      (q.val ∣ m → P (m / q.val)) → P (q.val * m))
    (hn : 0 < n) (hr : Rough B n) : P n := by
  induction n using Auto.Euler.induction with
  | zero => omega
  | one => exact base
  | step q m hm ih ih' =>
    obtain ⟨hq, hrm⟩ := rough_mul.mp hr
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    exact step q ((rough_prime q).mp hq) m hm' hrm (ih hm' hrm) fun hd =>
      ih' hd (Nat.div_pos (Nat.le_of_dvd hm' hd) q.prop.pos) (hrm.div hd)

namespace Atlas
variable (A : Atlas)
open Filter

@[simp] theorem pp_zero (q) : A.pp q 0 = 1 := by rw [pp]
@[simp] theorem pp_one (q) : A.pp q 1 = A.trace q := by rw [pp]
@[simp] theorem coeff_zero : A.coeff 0 = 0 := Auto.Euler.term_zero ..
@[simp] theorem coeff_one : A.coeff 1 = 1 := Auto.Euler.term_one ..

theorem pp_fin (n : ℕ) :
    Function.HasFiniteMulSupport (fun q => A.pp q (n.factorization q.val)) := by
  change ∀ᶠ q in cofinite, _ = 1
  exact (large_val n).mono fun q h => by rw [Nat.factorization_eq_zero_of_lt h, pp_zero]

private theorem pp_eq_factor (q : Nat.Primes) : A.pp q = Auto.Euler.factor A.trace A.det q := by
  funext k
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k hk hk' => rw [pp, Auto.Euler.factor, hk, hk']

theorem coeff_pp (q : Nat.Primes) (k : ℕ) : A.coeff (q.val ^ k) = A.pp q k := by
  rw [coeff, Auto.Euler.term_prime_pow, A.pp_eq_factor]

theorem coeff_prime (q) : A.coeff q.val = A.trace q :=
  Auto.Euler.term_prime ..

theorem coeff_mul (h : m.Coprime n) : A.coeff (m*n) = A.coeff m * A.coeff n :=
  Auto.Euler.term_mul _ _ h

theorem coeff_rec (q : Nat.Primes) (n : ℕ) :
    A.coeff (q.val * n) =
      A.trace q * A.coeff n - if q.val ∣ n then A.det q * A.coeff (n/q.val) else 0 :=
  Auto.Euler.term_prime_mul ..

@[simp] theorem cut_zero (B) : A.cut B 0 = 0 := by simp [cut]
@[simp] theorem cut_one (B) : A.cut B 1 = 1 := by simp [cut, rough_one]

theorem cut_prime (q : Nat.Primes) (hq : B < q.val) : A.cut B q.val = A.trace q := by
  rw [cut, ite_eq_left ((rough_prime q).2 hq), coeff_prime]

theorem cut_rec (q : Nat.Primes) (hq : B < q.val) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then A.det q * A.cut B (n/q.val) else 0 := by
  simp only [cut, rough_mul, (rough_prime q).2 hq, true_and, coeff_rec]
  by_cases h : q.val ∣ n
  · simp only [ite_eq_left h, rough_div_iff hq h]
    split
    · rfl
    · simp
  · rw [ite_eq_right h, ite_eq_right h]
    split
    · rfl
    · simp

theorem cut_rec_good (q : Nat.Primes) (hq : B < q.val) (hg : A.good q) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then (q.val : ℤ) * A.cut B (n/q.val) else 0 := by
  rw [A.cut_rec q hq, det, ite_eq_left hg]

/-- Recognition by the Hecke recurrence. -/
theorem hear {V : Type*} [AddCommGroup V] (a : ℕ → V)
    (ha : ∀ q : Nat.Primes, B < q.val → ∀ m : ℕ, 0 < m → Rough B m →
      a (q.val * m) = A.trace q • a m - if q.val ∣ m then A.det q • a (m/q.val) else 0)
    (hn : 0 < n) (hr : Rough B n) :
    a n = A.coeff n • a 1 := by
  refine rough_rec (P := fun n => a n = A.coeff n • a 1) ?_ ?_ hn hr
  · rw [coeff_one, one_smul]
  intro q hq m hm hr' ih ih'
  rw [ha q hq m hm hr', ih, coeff_rec, sub_smul, mul_smul]
  split
  · next h => rw [ih' h, mul_smul]
  · rw [zero_smul]

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
