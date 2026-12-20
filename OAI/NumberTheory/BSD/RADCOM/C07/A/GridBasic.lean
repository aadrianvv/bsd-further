/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Grid
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis

/-!
# Grid lemmas and superadditivity of amounts
-/

@[expose] public section
noncomputable section
open Set
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Grid

variable {L : Type*} [Lattice L] {G : Grid L} {B B' A : Box} {r : L → ℝ} {m : ℝ}
variable {x y : Box → L} {D a b : Cell}

theorem Basic.lo_hi (Gd : G.Basic B) : G.lo ≤ G.hi :=
  (Gd.bound le_rfl).1.trans (Gd.bound le_rfl).2

theorem Basic.nested (Gd : G.Basic B) : G.Nested B G.box :=
  ⟨fun _ h => ⟨le_rfl, (Gd.bound h).2⟩, Gd.anti⟩

theorem Nested.mem (hx : G.Nested B x) (Gd : G.Basic B) (h : A ≤ B) :
    x A ∈ Icc G.lo G.hi :=
  ⟨(Gd.bound h).1.trans (hx.bound h).1, (hx.bound h).2⟩

theorem Nested.inf (hx : G.Nested B x) (hy : G.Nested B y) :
    G.Nested B (fun A => x A ⊓ y A) where
  bound _ h := ⟨le_inf (hx.bound h).1 (hy.bound h).1, inf_le_of_left_le (hx.bound h).2⟩
  anti _ _ h h' := inf_le_inf (hx.anti h h') (hy.anti h h')

theorem Nested.sup_const (hx : G.Nested B x) {p : L} (hp : p ≤ G.hi) :
    G.Nested B (fun A => x A ⊔ p) where
  bound _ h := ⟨le_sup_of_le_left (hx.bound h).1, sup_le (hx.bound h).2 hp⟩
  anti _ _ h h' := sup_le_sup_right (hx.anti h h') _

theorem BandExact.inf (hx : BandExact B x) (hy : BandExact B y) :
    BandExact B (fun A => x A ⊓ y A) := by
  intro A l r h s
  rw [inf_inf_inf_comm, hx h s, hy h s]

theorem onCell_mono (h : x D.box ≤ y D.box) :
    G.onCell x D ≤ G.onCell y D :=
  inf_le_inf_left _ h

theorem onCell_le : G.onCell x D ≤ G.box D.floor :=
  inf_le_left

theorem onCell_inf (G : Grid L) (x y : Box → L) (D : Cell) :
    G.onCell (fun A => x A ⊓ y A) D = G.onCell x D ⊓ G.onCell y D := by
  symm; rw [onCell, onCell, inf_inf_inf_comm, inf_idem]; rfl

theorem Basic.onCell_box (Gd : G.Basic B) (hD : D.box ≤ B) :
    G.onCell G.box D = G.box D.box :=
  inf_eq_right.mpr (Gd.anti D.floor_le hD)

theorem Nested.le_onCell (hx : G.Nested B x) (Gd : G.Basic B) (hD : D.box ≤ B) :
    G.box D.box ≤ G.onCell x D :=
  le_inf (Gd.anti D.floor_le hD) (hx.bound hD).1

theorem Nested.onCell_mem (hx : G.Nested B x) (Gd : G.Basic B) (hD : D.box ≤ B) :
    G.onCell x D ∈ Icc G.lo G.hi :=
  ⟨(Gd.bound hD).1.trans (hx.le_onCell Gd hD),
    inf_le_of_right_le (hx.bound hD).2⟩

theorem Basic.cell_floor (Gd : G.Basic B) (h : A ≤ B) :
    G.box A.cell.floor = G.hi :=
  Gd.zero (A.cell.floor_le.trans h) rfl

theorem Nested.onCell_cell (hx : G.Nested B x) (Gd : G.Basic B) (h : A ≤ B) :
    G.onCell x A.cell = x A := by
  rw [onCell, Gd.cell_floor h, Box.box_cell, inf_eq_right]
  exact (hx.bound h).2

theorem Uniform.amount_box (U : G.Uniform B r m) (Gd : G.Basic B) (hD : D.box ≤ B) :
    G.amount r G.box D = m * D.area := by
  rw [amount, Gd.onCell_box hD, D.area_eq, mul_sub,
    ← U.mass hD, ← U.mass (D.floor_le.trans hD)]
  ring

theorem Nested.amount_cell (hx : G.Nested B x) (Gd : G.Basic B) (h : A ≤ B) :
    G.amount r x A.cell = r G.hi - r (x A) := by
  rw [amount, Gd.cell_floor h, hx.onCell_cell Gd h]

section
variable (Gd : G.Basic B) (v : IsValOn G.lo G.hi r)
include Gd v

theorem amount_anti (hx : G.Nested B x) (hy : G.Nested B y) (hD : D.box ≤ B)
    (le : x D.box ≤ y D.box) :
    G.amount r y D ≤ G.amount r x D :=
  sub_le_sub_left (v.mono (hx.onCell_mem Gd hD) (hy.onCell_mem Gd hD) (onCell_mono le)) _

theorem amount_nonneg (hx : G.Nested B x) (hD : D.box ≤ B) :
    0 ≤ G.amount r x D :=
  sub_nonneg.mpr <| v.mono (hx.onCell_mem Gd hD) (Gd.bound (D.floor_le.trans hD)) onCell_le

omit Gd v in
private theorem sup_le_hi_mem {p q : L} (hp : p ∈ Icc G.lo G.hi) (hq : q ∈ Icc G.lo G.hi) :
    p ⊔ q ∈ Icc G.lo G.hi :=
  ⟨le_sup_of_le_left hp.1, sup_le hp.2 hq.2⟩

omit v in
theorem onCell_hsplit (band : BandExact B x) (hD : D.box ≤ B) (s : D.HSplit a b) :
    G.onCell x D = G.onCell x a ⊓ G.onCell x b := by
  unfold onCell
  rw [← band hD s.box, ← Gd.split_inf (D.floor_le.trans hD) s.floor, inf_inf_inf_comm]

private theorem add_amount_hsplit (hx : G.Nested B x)
    (hD : D.box ≤ B) (s : D.HSplit a b) :
    G.amount r x a + G.amount r x b =
      r (G.box D.floor) - r (G.onCell x a ⊓ G.onCell x b) := by
  have ha := s.left.1.trans hD
  have hb := s.right.1.trans hD
  have hf := D.floor_le.trans hD
  have xa := hx.onCell_mem Gd ha
  have xb := hx.onCell_mem Gd hb
  have supEq : G.onCell x a ⊔ G.onCell x b = G.hi :=
    (sup_le xa.2 xb.2).antisymm <| (Gd.split_sup hD s.box).ge.trans
      (sup_le_sup (hx.le_onCell Gd ha) (hx.le_onCell Gd hb))
  have vh := v.val xa xb
  rw [supEq] at vh
  have wf := v.val (Gd.bound (a.floor_le.trans ha)) (Gd.bound (b.floor_le.trans hb))
  rw [Gd.split_inf hf s.floor, Gd.split_sup hf s.floor] at wf
  unfold amount
  linarith only [vh, wf]

theorem amount_hsplit (hx : G.Nested B x) (band : BandExact B x)
    (hD : D.box ≤ B) (s : D.HSplit a b) :
    G.amount r x D = G.amount r x a + G.amount r x b := by
  rw [add_amount_hsplit Gd v hx hD s, amount, onCell_hsplit Gd band hD s]

theorem amount_super (hx : G.Nested B x) :
    B.cell.Super (G.amount r x) := by
  intro D a b hD s
  have hd := hD.1
  have ha := s.left.1.trans hd
  have hb := s.right.1.trans hd
  have hf := D.floor_le.trans hd
  have xd := hx.onCell_mem Gd hd
  have xa := hx.onCell_mem Gd ha
  have xb := hx.onCell_mem Gd hb
  rcases s with s | s
  · rw [add_amount_hsplit Gd v hx hd s, amount]
    apply sub_le_sub_left
    apply v.mono xd ⟨le_inf xa.1 xb.1, inf_le_of_left_le xa.2⟩
    exact le_inf
      (inf_le_inf (Gd.anti s.floor.left hf) (hx.anti s.left.1 hd))
      (inf_le_inf (Gd.anti s.floor.right hf) (hx.anti s.right.1 hd))
  · have w := Gd.bound (b.floor_le.trans hb)
    have v₁ := v.val xd w
    have v₂ := v.mono (sup_le_hi_mem xd w) xa <| sup_le
      (inf_le_inf (congrArg G.box s.bottom).ge (hx.anti s.left.1 hd))
      ((congrArg G.box s.middle).le.trans (hx.le_onCell Gd ha))
    have eq : G.onCell x D ⊓ G.box b.floor = G.onCell x b := by
      have le : G.box b.floor ≤ G.box D.floor := by
        rw [s.middle, ← s.bottom]
        exact Gd.anti a.floor_le ha
      rw [inf_comm, onCell, ← inf_assoc, inf_eq_left.mpr le, ← s.top]
      rfl
    rw [eq] at v₁
    unfold amount
    rw [s.bottom]
    linarith only [v₁,v₂]

end

end OAI.NumberTheory.BSD.RADCOM.Cones.Grid
