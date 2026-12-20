/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import Mathlib.Data.ZMod.Basic

/-!
Internal ZMod type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA


@[internal] def HZMod (n : ℕˢ) : Obj := ★(ZMod n)

variable (n : ℕˢ)

instance : Zero (HZMod n) := ⟨★(0)⟩
instance : Add (HZMod n) := ⟨fun x y => ★(x + y)⟩
instance : Neg (HZMod n) := ⟨fun x => ★(-x)⟩
instance : Sub (HZMod n) := ⟨fun x y => ★(x - y)⟩

instance : Nonempty (HZMod n) := ⟨0⟩

theorem HZMod.finite (h : n ≠ 0) : HFinite (HZMod n) := by
  standardize with h
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HZMod n) :=
  HZMod.finite n (NeZero.ne _)

instance : One (HZMod n) := ⟨★(1)⟩
instance : Mul (HZMod n) := ⟨fun x y => ★(x * y)⟩

@[internal] def HZMod.val {n : ℕˢ} (x : HZMod n) : ℕˢ := ★(x.val)

end OAI.NumberTheory.RankCircuits.NSA
