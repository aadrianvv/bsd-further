/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Play
public import OAI.NumberTheory.RankCircuits.Freeze.SpectrumWard
public import OAI.NumberTheory.RankCircuits.Freeze.HWard
public import OAI.NumberTheory.RankCircuits.Archive.ClonePM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq EC Igneous Square

namespace Igneous.Rack

variable {E : Env} {r : Rack} {j : Job E}

theorem play_clear (u : r.Line j) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ p, (j.floatCost n t).Cost (u p)) :
    Clear (play u) (↑(Nat.card (r.Registry j) * E.purge n))
      (2*Real.log (Nat.card (r.Registry j)) + E.apron n + t) := by
  classical
  let := Fintype.ofFinite (r.Actor j)
  rw [← soundboard_mat,← soundboard_den]
  exact (r.soundboard j).float_clear ht h

end Igneous.Rack

namespace Harp

variable (E : Env)

/-- Log Fourier denominator. -/
@[internal] def pitchRange : ℝˢ := hlog (hcard (Registry E))

@[scoped trop_trigger pitchRange]
theorem pitchRange_cost : 0 ≤ pitchRange E ∧ pitchRange E ≺ Q 600 := by
  change 0 ≤ Ramp.info (Registry E) ∧ Ramp.info (Registry E) ≺ Q 600
  refine ⟨Ramp.info_nonneg _, ?_⟩
  rw [Registry,GridM,Ramp.info_array,Ramp.info_grid,master_cast]
  unfold Axis
  have prod (I J : Obj.{0}) :
      (hcard (I ×ᵢ J) : ℝˢ) = (hcard I : ℝˢ) * hcard J := by
    standardize; rw [Nat.card_prod,Nat.cast_mul]
  rw [prod]
  trop [row_card_bound,col_card_bound]

@[internal] def tax (n : ℕˢ) : (field E).K :=
  (field E).nn (hcard (Registry E) * purge E n)

@[internal, trop_unfold] def fare (n : ℕˢ) (t : ℝˢ) :=
  2 * pitchRange E + apron E n + t

variable {E}

@[internal] def Billed (n : ℕˢ) (t : ℝˢ) (u : Line E) :=
  ★[j := job E](∀ p, (j.floatCost n t).Cost (u p))

variable {n : ℕˢ} {t : ℝˢ} {u : Line E}

theorem Billed.clears (h : Billed n t u) (ht : 0 ≤ t) :
    NF.Clears (play u) (tax E n) (fare E n t) := by
  standardize with h ht; exact Rack.play_clear u ht h

theorem Billed.awake (h : Billed n t u) (ht : 0 ≤ t) :
    NF.Clears (awaken E (play u)) (tax E n) (fare E n t) :=
  (awaken_clone E).clears (h.clears ht)

@[internal] def Shielded (n : ℕˢ) (t : ℝˢ) (u : Line E) := ∀ p, Ward E n t (u p)

theorem Shielded.ringing (h : Shielded n t u) : Ringing u := fun p => (h p).ne

theorem Shielded.billed (h : Shielded n t u) : Billed n t u := by
  standardize with h; exact fun p => (h p).cost

theorem Shielded.mono (h : Shielded n t u) {m : ℕˢ} {s : ℝˢ}
    (nm : n ≤ m) (ts : t ≤ s) : Shielded m s u :=
  fun p => (h p).mono nm ts

end Harp
end OAI.NumberTheory.RankCircuits
