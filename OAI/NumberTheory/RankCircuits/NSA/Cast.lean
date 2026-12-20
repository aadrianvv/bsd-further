/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import Mathlib.Data.Rat.Cast.Order
public import OAI.NumberTheory.RankCircuits.NSA.Algebra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-! Hyper casts -/

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℕˢ

@[simp, norm_cast] theorem hnatCast_id (x : X) :
    (hnatCast x : X) = x := by standardize; rfl

@[simp] theorem hnatCast_std [NatCast α] (x : ℕ) :
    (hnatCast (std x) : K) = ↑x := by standardize; rfl

variable [Semiring α]

/-- Hyper Nat cast as ring hom. -/
abbrev hnatCastHom (α : Type u) [Semiring α] : X →+* Hy α where
  toFun := hnatCast
  map_zero' := by standardize; simp
  map_one' := by standardize; simp
  map_add' := by standardize; simp
  map_mul' := by standardize; simp

@[simp] theorem hnatCastHom_apply (x : X) : hnatCastHom α x = hnatCast x := rfl

@[simp, norm_cast] theorem hnatCast_zero :
    (hnatCast 0 : K) = 0 :=
  map_zero (hnatCastHom α)

@[simp, norm_cast] theorem hnatCast_one :
    (hnatCast 1 : K) = 1 :=
  map_one (hnatCastHom α)

@[simp, norm_cast] theorem hnatCast_natCast (n : ℕ) :
    (hnatCast ↑n : K) = ↑n :=
  map_natCast (hnatCastHom α) _

@[simp, norm_cast] theorem hnatCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hnatCastHom α) _

@[norm_cast] theorem hnatCast_add (x y : X) :
    (hnatCast (x+y) : K) = (↑x : K) + ↑y :=
  map_add (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_mul (x y : X) :
    (hnatCast (x*y) : K) = (↑x : K) * ↑y :=
  map_mul (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_pow (x : X) (n : ℕ) :
    (hnatCast (x^n) : K) = (↑x : K)^n :=
  map_pow (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_hpow (x : X) (n : ℕˢ) :
    (hnatCast (x^n) : K) = (↑x : K)^n := by standardize; exact Nat.cast_pow ..

@[simp, norm_cast] theorem hnatCast_inj [CharZero α] {x y : X} :
    (x : K) = ↑y ↔ x = y := by standardize; simp

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hnatCast_strictMono : StrictMono (hnatCast : X → K) := by
  intro x y
  standardize
  exact Nat.cast_lt.mpr

@[simp, norm_cast] theorem hnatCast_le {x y : X} :
    (x : K) ≤ ↑y ↔ x ≤ y := hnatCast_strictMono.le_iff_le

@[simp, norm_cast] theorem hnatCast_lt {x y : X} :
    (x : K) < ↑y ↔ x < y := hnatCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℤˢ

@[simp, norm_cast] theorem hintCast_id (x : X) :
    (hintCast x : X) = x := by standardize; rfl

@[simp] theorem hintCast_std [IntCast α] (x : ℤ) :
    (hintCast (std x) : K) = ↑x := by standardize; rfl

variable [Ring α]

/-- Hyper Int cast as ring hom. -/
abbrev hintCastHom (α : Type u) [Ring α] : X →+* Hy α where
  toFun := hintCast
  map_zero' := by standardize; simp
  map_one' := by standardize; simp
  map_add' := by standardize; simp
  map_mul' := by standardize; simp

@[simp] theorem hintCastHom_apply (x : X) : hintCastHom α x = hintCast x := rfl

@[simp, norm_cast] theorem hintCast_zero :
    (hintCast 0 : K) = 0 :=
  map_zero (hintCastHom α)

@[simp, norm_cast] theorem hintCast_one :
    (hintCast 1 : K) = 1 :=
  map_one (hintCastHom α)

@[simp, norm_cast] theorem hintCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hintCastHom α) _

@[simp, norm_cast] theorem hintCast_hnatCast (x : ℕˢ) :
    (hintCast ↑x : K) = ↑x := by standardize; simp

@[norm_cast] theorem hintCast_add (x y : X) :
    (hintCast (x+y) : K) = (↑x : K) + ↑y :=
  map_add (hintCastHom α) _ _

@[norm_cast] theorem hintCast_mul (x y : X) :
    (hintCast (x*y) : K) = (↑x : K) * ↑y :=
  map_mul (hintCastHom α) _ _

@[norm_cast] theorem hintCast_sub (x y : X) :
    (hintCast (x-y) : K) = (↑x : K) - ↑y :=
  map_sub (hintCastHom α) _ _

@[simp, norm_cast] theorem hintCast_neg (x : X) :
    (hintCast (-x) : K) = -(↑x : K) :=
  map_neg (hintCastHom α) _

@[norm_cast] theorem hintCast_pow (x : X) (n : ℕ) :
    (hintCast (x^n) : K) = (↑x : K)^n :=
  map_pow (hintCastHom α) _ _

@[simp, norm_cast] theorem hintCast_inj [CharZero α] {x y : X} :
    (x : K) = ↑y ↔ x = y := by standardize; simp

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hintCast_strictMono : StrictMono (hintCast : X → K) := by
  intro x y
  standardize
  exact Int.cast_lt.mpr

@[simp, norm_cast] theorem hintCast_le {x y : X} :
    (x : K) ≤ ↑y ↔ x ≤ y := hintCast_strictMono.le_iff_le

@[simp, norm_cast] theorem hintCast_lt {x y : X} :
    (x : K) < ↑y ↔ x < y := hintCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℚˢ

@[simp, norm_cast] theorem hratCast_id (x : X) :
    (hratCast x : X) = x := by standardize; rfl

@[simp] theorem hratCast_std [RatCast α] (x : ℚ) :
    (hratCast (std x) : K) = ↑x := by standardize; rfl

variable [Field α] [CharZero α]

/-- Hyper Rat cast as ring hom. -/
abbrev hratCastHom (α : Type u) [Field α] [CharZero α] : X →+* Hy α where
  toFun := hratCast
  map_zero' := by standardize; simp
  map_one' := by standardize; simp
  map_add' := by standardize; simp
  map_mul' := by standardize; simp

@[simp] theorem hratCastHom_apply (x : X) : hratCastHom α x = hratCast x := rfl

variable [LinearOrder α] [IsStrictOrderedRing α]

omit [CharZero α]

end

theorem hnat_lt {x y : ℕˢ} : x < y ↔ x + 1 ≤ y := by standardize; omega
theorem hint_lt {x y : ℤˢ} : x < y ↔ x + 1 ≤ y := by standardize; omega

theorem std_lt_idx (n : ℕ) : std n < idx := by
  have t : atIndex (n < ·) idx :=
    (atIndex_idx _).mpr (ShelfModel.idx_ge (fun _ => n+1))
  standardize with t
  exact t

end OAI.NumberTheory.RankCircuits.NSA
