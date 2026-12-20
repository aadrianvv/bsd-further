/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open Multiplicative

def Spot.ballA (v : Spot K r) : Subgroup (Multiplicative v.F) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup v.int.toAddSubgroup

def B.ballA (K : Type) [Field K] [NumberField K] (r : Row) :
    Subgroup (Multiplicative (B K r)) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup (int K r).toAddSubgroup

abbrev Place.ballA (v : Place K) := v.spot.ballA

/- Local helpers for less expensive defeq in kernel replay. -/

private lemma group_compact {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsCompact (s : Set R)) :
    IsCompact (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

private lemma group_open {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsOpen (s : Set R)) :
    IsOpen (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

namespace Spot

@[simp] lemma ballA_none (v : Spot K none) : v.ballA = ⊥ := by simp [ballA]

lemma ballA_some (v : Spot K (some p)) :
    v.ballA = AddSubgroup.toSubgroup v.int.toAddSubgroup := by simp [ballA]

lemma ballA_compact (v : Spot K r) : IsCompact (v.ballA : Set (Multiplicative v.F)) := by
  cases r
  · simp
  rw [ballA_some]; exact group_compact _ v.int_compact

lemma ballA_open (v : Spot K (some p)) : IsOpen (v.ballA : Set (Multiplicative v.F)) := by
  rw [ballA_some]; exact group_open _ v.int_open

end Spot

namespace B

@[simp] lemma ballA_none : ballA K none = ⊥ := by simp [ballA]
lemma ballA_some :
    ballA K (some p) = AddSubgroup.toSubgroup (int K (some p)).toAddSubgroup := by simp [ballA]

end B

lemma Place.ballA_late : ∀ᶠ v : Place K in cofinite, v.ballA =
    AddSubgroup.toSubgroup v.int.toAddSubgroup :=
  Place.cofinite_iff.mpr (cofinite_row.mpr (Eventually.of_forall fun _ v => v.ballA_some))

namespace Ade

variable (K)

abbrev placeA : Bank (Multiplicative (Ade K)) (fun v : Place K => Multiplicative v.F) where
  get v := AddMonoidHom.toMultiplicative v.read.toAddMonoidHom
  send v := AddMonoidHom.toMultiplicative v.send.toAddMonoidHom
  std v := v.ballA
  compact_std v := v.spot.ballA_compact
  open_std := Place.cofinite_iff.mpr (cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballA_open))
  get_send v x := v.read_send (toAdd x)
  get_send_of_ne h x := Place.read_send_of_ne h (toAdd x)
  ext := (placeDisplay K).extA
  fill := (placeDisplay K).fillA Place.ballA_late
  tendsto' := (placeDisplay K).tendstoA Place.ballA_late

end Ade
end OAI.NumberTheory.RankCircuits.LT
