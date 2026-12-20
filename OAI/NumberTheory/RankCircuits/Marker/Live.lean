/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Igneous.Rack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

instance : NeZero markerCount := ⟨markerCount_pos.ne'⟩
instance : Nonempty Marker := by
  have p := markerCount_pos
  standardize with p; exact ⟨⟨0,p⟩⟩

@[internal] def pool (k : ℕˢ) : IPred Marker :=
  ★[n := markerCount](fun i => i.val + k < n)

@[internal] def retired (k : ℕˢ) : IPred Marker :=
  ★[n := markerCount](fun i => ¬i.val + k < n)

theorem mem_pool (i : Marker) (k : ℕˢ) :
    i ∈ pool k ↔ hval i + k < markerCount := by standardize; rfl

theorem pool_anti {k l : ℕˢ} (le : k ≤ l) {i : Marker} (hi : i ∈ pool l) : i ∈ pool k := by
  standardize with le hi; omega

@[simp] theorem mem_pool_zero (i : Marker) : i ∈ pool 0 := by standardize; simp

/-- Last live marker (assuming retirement budget). -/
@[internal] def wick (k : ℕˢ) : Marker :=
  ★[n := markerCount,p := markerCount_pos](⟨n-1-k, by omega⟩)

theorem pool_card (k : ℕˢ) : hcard (ISub (pool k)) = markerCount - k := by
  standardize
  rw [← Nat.card_fin (_ - k)]
  exact Nat.card_congr {
    toFun := fun ⟨⟨i,_⟩,h⟩ => ⟨i, by dsimp at h; omega⟩
    invFun := fun ⟨i,_⟩ => ⟨⟨i,by omega⟩, by dsimp; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Retirement budget. -/
@[internal] def RetireOK (k : ℕˢ) : Prop := (k : ℝˢ) ≤ Q 451

variable {k : ℕˢ}

theorem RetireOK.room (hk : RetireOK k) : k < markerCount := by
  unfold RetireOK at hk
  have : (k : ℝˢ) < markerCount := by trop
  standardize with this; exact_mod_cast this

theorem RetireOK.wick_mem (hk : RetireOK k) : wick k ∈ pool k := by
  have room := hk.room
  standardize with room; dsimp; omega

theorem wick_retire {l : ℕˢ} (h : k < l) : wick k ∉ pool l := by
  standardize with h; dsimp; omega

@[simp] theorem hval_wick (k : ℕˢ) : hval (wick k) = markerCount - 1 - k := by standardize; rfl

theorem RetireOK.pool_card_cast (hk : RetireOK k) :
    (hcard (ISub (pool k)) : ℝˢ) = m - k := by
  rw [pool_card, ← markerCount_cast]
  have room := hk.room
  standardize with room; exact Nat.cast_sub room.le

theorem RetireOK.plenty (hk : RetireOK k) :
    m/2 ≤ (hcard (ISub (pool k)) : ℝˢ) := by
  rw [hk.pool_card_cast]
  unfold RetireOK at hk; trop

end OAI.NumberTheory.RankCircuits.Igneous
