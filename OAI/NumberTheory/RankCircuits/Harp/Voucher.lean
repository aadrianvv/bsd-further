/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Book
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

variable {E : Env} {C : Obj.{0}}

/-- Colored coupon certificate. -/
@[internal] def Voucher (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (d e m n : ℕˢ) (u : Line E) :=
  ★[j := job E](Spectral.ColoredDraw j c s t d e m n u)

@[internal] def Distinct (T H : Pick E) :=
  ★(pr T.label ≠ pr H.label)

theorem voucher_probe_smul (T : Pick E) (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (a : ℤˢ) :
    Voucher c s t (2*★(a.natAbs^2)) 0 0 0 (probeLine (a • s) T) := by
  standardize
  exact T.draw_smul c s t a

namespace Atlas

abbrev Through (a : ℕˢ) := HFin (a+1)

@[internal] def powers (u : Line E) (a : ℕˢ) : Book E (Through a) :=
  opack fun i => u ^ hval i

theorem powers_apply (u : Line E) (a i) : powers u a i = u ^ hval i := by standardize; rfl

theorem hval_le {a} (i : Through a) : hval i ≤ a := by
  standardize; exact Nat.le_of_lt_succ i.isLt

@[internal] def column (s : Rod E) (T H : Pick E) (a : ℕˢ) :=
  overlay (powers (probeLine s T) a) (powers (probeLine s H) 1)

@[internal] def pairBound (m : ℕˢ) : IPred (Through m ×ᵢ Through m) :=
  ★(fun p => p.1.val + p.2.val ≤ m)

abbrev PairBound (m : ℕˢ) := ISub (pairBound m)

@[internal] def fst {m : ℕˢ} (p : PairBound m) : ℕˢ := ★(p.val.1.val)

@[internal] def snd {m : ℕˢ} (p : PairBound m) : ℕˢ := ★(p.val.2.val)

@[internal] def dewPair (s t : Rod E) (m : ℕˢ) : Book E (PairBound m) :=
  opack fun p => tiltLine s ^ fst p * tiltLine t ^ snd p

@[internal] def atlas (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (T H U G : Pick E) (a b m : ℕˢ) :=
  overlay (overlay (overlay (column s T H a) (column t U G b)) (patchBook c))
    (dewPair s t m)

end Atlas
open Atlas

end OAI.NumberTheory.RankCircuits.Harp
