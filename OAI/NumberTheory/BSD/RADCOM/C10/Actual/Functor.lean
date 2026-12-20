/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Arrows
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Width

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Sheet.Arr Sheet.Ob

theorem Plug.To.trans {p q s : Plug} (h : p.To q) (h' : q.To s) : p.To s := by
  cases h with
  | refl => exact h'
  | spr hp hle hu =>
    cases h' with
    | refl => exact .spr hp hle hu
    | spr hp' hle' => exact .spr hp' (hle'.trans hle) hu
  | ind h =>
    cases h' with
    | refl => exact .ind h
    | ind h' => exact .ind (h'.trans h)

namespace Kit
variable (s : Kit) [s.PlugLaw] {I : Type} [Fintype I]

/-! ## Individual -/

section
variable (v : Ind I) (k : ℕ) {l r l' r' l'' r'' : ℝ}

lemma between_self (l r : ℝ) : s.between v k l r l r = (s.window v k l r).id :=
  s.exit_self ..

lemma between_comp (h : Set.Ico l' r' ⊆ Set.Ico l r)
    (h' : Set.Ico l'' r'' ⊆ Set.Ico l' r') :
    s.between v k l' r' l'' r'' ⊚ s.between v k l r l' r' = s.between v k l r l'' r'' :=
  s.exit_comp _ (.ind h) (.ind h')

lemma between_epi (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    (s.between v k l r l' r').Epi :=
  s.exit_epi _ (.ind h)

lemma project_self : s.project v k 0 v.h = (s.full v k).id :=
  s.exit_self ..

lemma project_epi (h : Set.Ico l r ⊆ Set.Ico 0 v.h) :
    (s.project v k l r).Epi :=
  s.between_epi v k h

lemma rk_window_le (l r : ℝ) :
    (s.window v k l r).rk ≤ max (r-l) 0 :=
  s.rk_plug_ind_le ..

lemma rk_window (h : l ≤ r) (hb : r-l ≤ v.b) :
    (s.window v k l r).rk = r-l :=
  s.rk_plug_ind _ h (fun x => hb.trans (s.le_indWidth v x))

lemma rk_full (h : v.h = v.b) : (s.full v k).rk = v.b := by
  rw [full, s.rk_window _ _ (v.nonneg.trans v.fits) (by rw [sub_zero, h]), sub_zero, h]

end

omit [s.PlugLaw] in
lemma rk_ten {ι : Type*} (S : Finset ι) (X : ι → s.N.Ob) :
    (S.ten X).rk = ∏ i ∈ S, (X i).rk := by
  rw [Finset.map_ten' rk s.rk_one s.rk_mul, Finset.ten_eq_prod]

/-! ## Anchors -/

lemma ancRetag_self (t : I ↪ ℕ) :
    s.ancRetag t t = (s.anc t).id := by
  rw [ancRetag, anc, id_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_self ..)

lemma ancRetag_comp (t u v : I ↪ ℕ) :
    s.ancRetag u v ⊚ s.ancRetag t u = s.ancRetag t v := by
  unfold ancRetag
  rwₒ [ten_comp_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_comp ..)

/-! ## Pin arrays -/

section
variable (P : Pins I) (c c' c'' : P.J ↪ Shade) {r r' r'' : P.J → ℝ}

lemma pinBetween_self (r : P.J → ℝ) :
    s.pinBetween P c r r = (s.pinWindows P c r).id := by
  rw [pinBetween, pinWindows, id_ten]
  exact Finset.ten_congr' (fun _ _ => s.exit_self ..)

lemma pinProject_self :
    s.pinProject P c 1 = (s.plate P c).id :=
  s.pinBetween_self ..

variable (r r')

lemma pinWindowsRetag_self :
    s.pinWindowsRetag P c c r = (s.pinWindows P c r).id := by
  rw [pinWindowsRetag, pinWindows, id_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_self ..)

lemma pinWindowsRetag_comp :
    s.pinWindowsRetag P c' c'' r ⊚ s.pinWindowsRetag P c c' r = s.pinWindowsRetag P c c'' r := by
  unfold pinWindowsRetag
  rwₒ [ten_comp_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_comp ..)

lemma retag_pinBetween :
    s.pinWindowsRetag P c c' r' ⊚ s.pinBetween P c r r' =
      s.pinBetween P c' r r' ⊚ s.pinWindowsRetag P c c' r := by
  unfold pinWindowsRetag pinBetween
  rwₒ [ten_comp_ten, ten_comp_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_exit ..)

lemma plateRetag_self :
    s.plateRetag P c c = (s.plate P c).id :=
  s.pinWindowsRetag_self P c 1

lemma plateRetag_comp :
    s.plateRetag P c' c'' ⊚ s.plateRetag P c c' = s.plateRetag P c c'' :=
  s.pinWindowsRetag_comp P c c' c'' 1

lemma retag_pinProject :
    s.pinWindowsRetag P c c' r ⊚ s.pinProject P c r =
      s.pinProject P c' r ⊚ s.plateRetag P c c' :=
  s.retag_pinBetween P c c' 1 r

lemma rk_pinWindows (hpos : ∀ j, 0 < r j) (h : r ≤ 1) :
    (s.pinWindows P c r).rk = ∏ j, (r j) ^ s.a := by
  rw [pinWindows, s.rk_ten]
  exact Finset.prod_congr rfl
    (fun j _ => s.rk_plug_spr _ (s.one_le_sprWidth P j) (hpos j) (h j))

end

/-! ## Tray arrays -/

section
variable (A : Atom I) (d d' : A.K ↪ ℕ) {l r l' r' l'' r'' : A.K → ℝ}

lemma trayBetween_self (l r) :
    s.trayBetween A l r l r = (s.trayWindows A l r).id := by
  rw [trayBetween, trayWindows, id_ten]
  exact Finset.ten_congr' (fun _ _ => s.between_self ..)

lemma trayBetween_comp (h : ∀ k, Set.Ico (l' k) (r' k) ⊆ Set.Ico (l k) (r k))
    (h' : ∀ k, Set.Ico (l'' k) (r'' k) ⊆ Set.Ico (l' k) (r' k)) :
    s.trayBetween A l' r' l'' r'' ⊚ s.trayBetween A l r l' r' = s.trayBetween A l r l'' r'' := by
  unfold trayBetween
  rwₒ [ten_comp_ten]
  exact Finset.ten_congr' (fun k _ => s.between_comp _ _ (h k) (h' k))

lemma trayBetween_epi (h : ∀ k, Set.Ico (l' k) (r' k) ⊆ Set.Ico (l k) (r k)) :
    (s.trayBetween A l r l' r').Epi := by
  apply epi_ten
  exact fun k _ => s.between_epi _ _ (h k)

lemma trayProject_self :
    s.trayProject A 0 (fun k => (A.ind k).h) = (s.tray A).id :=
  s.trayBetween_self A 0 (fun k => (A.ind k).h)

lemma trayProject_comp (h : ∀ k, Set.Ico (l k) (r k) ⊆ Set.Ico 0 (A.ind k).h)
    (h' : ∀ k, Set.Ico (l' k) (r' k) ⊆ Set.Ico (l k) (r k)) :
    s.trayBetween A l r l' r' ⊚ s.trayProject A l r = s.trayProject A l' r' :=
  s.trayBetween_comp A (l := 0) (r := fun k => (A.ind k).h) h h'

variable (l r l' r')

lemma trayWindowsRetag_self :
    s.trayWindowsRetag A A.ink l r = (s.trayWindows A l r).id := by
  rw [trayWindowsRetag, trayWindows, id_ten]
  exact Finset.ten_congr' (fun _ _ => s.retag_self ..)

lemma trayRetag_self :
    s.trayRetag A A.ink = (s.tray A).id :=
  s.trayWindowsRetag_self A 0 (fun k => (A.ind k).h)

lemma rk_trayWindows (hl : l ≤ r) (hb : ∀ k, r k-l k ≤ (A.ind k).b) :
    (s.trayWindows A l r).rk = ∏ k, (r k-l k) := by
  rw [trayWindows, s.rk_ten]
  exact Finset.prod_congr rfl (fun k _ => s.rk_window _ _ (hl k) (hb k))

lemma rk_tray (hb : ∀ k, (A.ind k).h = (A.ind k).b) :
    (s.tray A).rk = ∏ k, (A.ind k).b := by
  rw [tray, s.rk_ten]
  exact Finset.prod_congr rfl (fun k _ => s.rk_full _ _ (hb k))

end

/-! ## Board -/

variable (A : Atom I)

lemma panelRetag_self : s.panelRetag A A.tint A.ink = (s.panel A).id := by
  rw [panelRetag, panel, s.plateRetag_self, s.trayRetag_self, id_mul]

lemma boardRetag_self (t) :
    s.boardRetag t t A A.tint A.ink = (s.board t A).id := by
  rw [boardRetag, board, s.ancRetag_self, s.panelRetag_self, id_mul]

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
