/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.ExitSlot
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet Ob Arr
open scoped Classical

variable (s : Kit) {I I' : Type} [Fintype I] [Fintype I']

/-! ## Passive diagonals -/

lemma passiveWindow_eq {v : Ind I} (hv : v.Passive) (k : ℕ) :
    s.passiveWindow k v.b = s.full v k := by
  rw [full, window, Fees.indPlug, Fees.indWidth_passive _ hv.ask, hv.length]
  rfl

lemma tray_two [s.PlugLaw] (A : Atom I) {i j : A.K} (h : i ≠ j) :
    s.tray A =
      (s.full (A.ind i) (A.ink i) * s.full (A.ind j) (A.ink j)) *
      s.trayOn A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j) := by
  rw [s.tray_slot A i, mul_assoc, trayErase, trayOn,
    Finset.ten_slot j (by simpa using h.symm) (s.commuteTrayFull A), Finset.filter_filter]
  rfl

variable [s.AtomLaw]

/-! ## Recoloring -/

variable {A : Atom I} {B : Atom I'} {f : I ↪ I'} {e : AtomEmb f A B}

/-! ## Unused anchors -/

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
