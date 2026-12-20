/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.TrayProducts

public section

namespace Finset
variable {ι : Type*} {M : Type*} [Monoid M]

lemma ten_slot [DecidableEq ι] {S : Finset ι} {g : ι → M} (i : ι) (hi : i ∈ S)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    S.ten g = g i * (S.filter (· ≠ i)).ten g := by
  have he : insert i (S.filter (· ≠ i)) = S := by
    ext j
    by_cases h : j = i
    · simp [h, hi]
    · simp [h]
  conv => lhs; rw [← he]
  exact ten_insert (by simp) (fun _ _ _ _ h => hc h)

lemma ten_univ_slot [DecidableEq ι] [Fintype ι] {g : ι → M} (i : ι)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    univ.ten g = g i * (univ.filter (· ≠ i)).ten g :=
  ten_slot i (mem_univ _) hc

end Finset

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet
open scoped Classical

variable (s : Kit) [s.PlugLaw] {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

section Individual

variable (k : A.K) (l r : ℝ)

lemma tray_slot : s.tray A = s.full (A.ind k) (A.ink k) * s.trayErase A k :=
  Finset.ten_univ_slot k (s.commuteTrayFull A)

lemma trayProject_slot (l r : A.K → ℝ)
    (h : ∀ i, i ≠ k → l i = 0 ∧ r i = (A.ind i).h) :
    s.trayProject A l r =
      s.project (A.ind k) (A.ink k) (l k) (r k) * (s.trayErase A k).id := by
  rw [trayProject, Finset.ten_univ_slot k (s.commuteTrayProject A l r)]
  apply congrArg
  rw [trayErase, trayOn, Ob.id_ten]
  refine Finset.ten_congr' ?_
  intro i hi
  obtain ⟨hl, hr⟩ := h i (Finset.mem_filter.mp hi).2
  rw [hl, hr, s.project_self]

lemma exitInd_trayProject (l r : A.K → ℝ)
    (h : ∀ i, i ≠ k → l i = 0 ∧ r i = (A.ind i).h) :
    s.exitInd t A k (l k) (r k) =
      (s.anc t).id * ((s.plate A.spr A.tint).id * s.trayProject A l r) := by
  rw [exitInd, restInd, Ob.id_mul, Ob.id_mul, s.trayProject_slot A k _ _ h,
    Commute.left_comm, Commute.left_comm _ (s.trayErase A k).id]
  all_goals
    apply Arr.commute_of_apart <;> simp <;> kit_apart

end Individual

section Pin

variable (P : Pins I) (c : P.J ↪ Shade)

lemma pinProject_slot (j : P.J) (r : P.J → ℝ) (h : ∀ i, i ≠ j → r i = 1) :
    s.pinProject P c r =
      s.exit (.spr (c j)) (s.sprPlug P j 1) (s.sprPlug P j (r j)) *
      (s.plateErase P c j).id := by
  refine (Finset.ten_univ_slot j (s.commutePinExit c 1 r)).trans ?_
  apply congrArg
  rw [plateErase, plateOn, Ob.id_ten]
  refine Finset.ten_congr' ?_
  intro i hi
  rw [h i (Finset.mem_filter.mp hi).2, Pi.one_apply, s.exit_self]

variable (j : A.spr.J) (r : ℝ)

lemma exitSpr_pinProject (r : A.spr.J → ℝ) (h : ∀ i, i ≠ j → r i = 1) :
    s.exitSpr t A j (r j) =
      (s.anc t).id * (s.pinProject A.spr A.tint r * (s.tray A).id) := by
  rw [exitSpr, restSpr, Ob.id_mul, Ob.id_mul, s.pinProject_slot _ _ j r h,
    Commute.left_comm, mul_assoc]
  apply Arr.commute_of_apart <;> simp <;> kit_apart

end Pin
end OAI.NumberTheory.BSD.RADCOM.C10.Kit
