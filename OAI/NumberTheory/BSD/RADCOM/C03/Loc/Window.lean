/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict

/-!
# Windows

For `l ≤ u`, `v.win l u A` is the cokernel of the transition
`v.step l u A` from the `l`-shift to the `u`-shift of `A`;
`winProj` the projection; `winArr` the window action on an arrow.
All can be written as reductions of duration `u-l` at the upper
endpoint. The choice is also literally the band for bundles.

For `l ≤ m ≤ u`, `winUp` (initial segment to whole) and `winDown`
(whole to final segment) give a sequence that's short exact for
bundles (right exact always).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

/- As elsewhere we use normal form throughout. -/
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] (v : W.Place)
variable (l u : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

theorem win_eq_red (A) :
    v.win l u A = v.red (u-l) (v.shift u A) :=
  (v.red_shift ..).symm

theorem winArr_eq_redArr (f) :
    v.winArr l u f = v.redArr (u-l) (v.shiftArr u f) :=
  (v.redArr_shiftArr ..).symm

theorem winProj_eq_reduce (A) :
    v.winProj l u A = v.reduce (u-l) (v.shift u A) :=
  (v.reduce_shift ..).symm

@[simp, wt] theorem src_winProj (A) :
    (v.winProj l u A).src = v.shift u A := by
  unfold winProj; wt

@[simp, wt] theorem tgt_winProj (A) :
    (v.winProj l u A).tgt = v.win l u A := by
  unfold winProj win; wt

@[wt] theorem epi_winProj (A) : (v.winProj l u A).Epi := by
  unfold winProj; wt

theorem winProj_eq_proj (A) :
    v.winProj l u A = (v.shift u A).proj (v.step l u A).im := by
  rw [winProj_eq_reduce, reduce_eq_proj, power, step_eq_incoming]

theorem win_eq_quot (A) :
    v.win l u A = (v.shift u A).quot (v.step l u A).im := by
  rw [← tgt_winProj, winProj_eq_proj, tgt_proj]

variable {l u}

@[wt] theorem killed_win (p : l ≤ u) (A) : v.Killed (u-l) (v.win l u A) := by
  rw [win_eq_red]
  exact v.killed_red (sub_nonneg.mpr p) _

@[wt] theorem tor_win (p : l ≤ u) (A) : W.Tor (v.win l u A) :=
  (v.killed_win p A).tor

theorem winProj_eq_bandProj (p : l ≤ u) (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  rw [winProj_eq_proj, v.step_eq_incl p a, bandProj]

theorem win_eq_band (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by
  rw [win_eq_quot, v.step_eq_incl p a, band]

variable (l u)

/-! ## Functoriality -/

/-! ## Subdivision -/

-- variables rendered in window order
section
variable (i j k : ℝ)

theorem winDown_eq_down (A) :
    v.winDown i j k A = v.down (k-i) (k-j) (v.shift k A) :=
  (v.down_shift ..).symm

theorem winDown_eq_reduce (A) :
    v.winDown i j k A = v.reduce (k-j) (v.win i k A) := by
  rw [winDown_eq_down, down, win_eq_red]

theorem winUp_eq_up (A) :
    v.winUp i j k A = v.up (j-i) (k-i) (v.shift k A) :=
  (v.up_shift ..).symm

@[simp, wt] theorem src_winDown (A) :
    (v.winDown i j k A).src = v.win i k A := by
  rw [winDown_eq_reduce, src_reduce]

theorem ker_winDown (A) :
    (v.winDown i j k A).ker = v.power (k-j) (v.win i k A) := by
  rw [winDown_eq_reduce, ker_reduce]

@[simp, wt] theorem tgt_winUp (A) :
    (v.winUp i j k A).tgt = v.win i k A := by
  rw [winUp_eq_up, tgt_up, win_eq_red]

@[simp, wt] theorem src_winUp (A) :
    (v.winUp i j k A).src = v.win i j A := by
  rw [winUp, src_shiftArr, src_up, ← shift_add,
    show k + (j-i-(k-i)) = j by ring, win]

theorem winUp_winProj (A) :
    v.winUp i j k A ⊚ v.winProj i j A =
      v.winProj i k A ⊚ v.step j k A := by
  have e := v.up_reduce (j-i) (k-i) (v.shift k A)
  rw [reduce_shift, ← shiftArr_add, show j-i-(k-i)+k = j by ring,
      show k-i-(j-i) = k-j by ring] at e
  rw [winUp_eq_up, winProj, e, winProj_eq_reduce, step_eq_incoming]

variable {i j k}

theorem im_winUp (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winUp i j k A).im = v.power (k-j) (v.win i k A) := by
  rw [winUp_eq_up, win_eq_red, v.im_up (sub_nonneg.mpr p) (sub_le_sub_right q i),
    show k-i-(j-i) = k-j by ring]

theorem exact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    Exact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨by wt, (v.im_winUp p q A).trans (v.ker_winDown ..).symm⟩

end

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
