/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Match
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-!
# Matching API

Use `RowHit` to certify concrete Matches:

* `E.hit i g hi hc : RowHit E a t g (unitRow i) (g i)`
* Add/subtract such facts (`RowHit.add`, `.sub`, `.neg`), Gaussian quarter-turn
  `.rotate`. All with the same axes t and labels g.
* Then `.matches hc`, where hc says axes have the right color. Also
  `.integral` and `.cols` for the row.

`exact E.matches_origin ..` for zero sites.

`E.exists_tuple_torsion` for a torsion world point specifying finite
axes of one color.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG.Space

/-- Fill a tuple in the world, at finitely many axes all of the same color.
Values on other axes are zero. -/
def atAxes (E : Curve) (a : Color) (t : Finset ℕ) (g : ℕ → (a.curve E).Point KB) :
    pt KB ⟶ E.world :=
  Hom.pi fun i => if i ∈ t then
    (a.curve E).points KB (g i) ≫ E.colorId KB (color i) a else 0

variable (E : Curve) {a : Color} {t : Finset ℕ} {i : ℕ}

lemma atAxes_axis (a : Color) (t : Finset ℕ) (g : ℕ → (a.curve E).Point KB) (i : ℕ) :
    E.atAxes a t g ≫ E.axis KB color i =
      if i ∈ t then (a.curve E).points KB (g i) ≫ E.colorId KB (color i) a else 0 := rfl

lemma atAxes_unitRow (g : ℕ → (a.curve E).Point KB) (hi : i ∈ t) (hc : color i = a) :
    E.atAxes a t g ≫ E.row kbI a color (QMat.unitRow i) =
      (a.curve E).points KB (g i) := by
  subst a
  rw [row_unitRow, atAxes_axis, ite_eq_left hi, colorId_self, Category.comp_id]

lemma nsmul_atAxes_eq_zero {g : ℕ → (a.curve E).Point KB} {n : ℕ}
    (hg : ∀ i ∈ t, n • g i = 0) :
    n • E.atAxes a t g = 0 := by
  apply axes_ext
  intro i
  rw [(E.axis_additive KB color i).zero_comp,
    (E.axis_additive KB color i).nsmul_comp, atAxes_axis]
  split
  next hi =>
    have hn := hg i hi
    have h := E.colorId_additive KB (color i) a
    rw [← h.nsmul_comp, ← map_nsmul, hn, map_zero, h.zero_comp]
  · exact smul_zero n

lemma atAxes_torsion {g : ℕ → (a.curve E).Point KB} (hg : ∀ i ∈ t, IsOfFinAddOrder (g i)) :
    IsOfFinAddOrder (E.atAxes a t g) := by
  let n := ∏ i ∈ t, addOrderOf (g i)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n, Finset.prod_pos (fun i hi => addOrderOf_pos_iff.mpr (hg i hi)), ?_⟩
  apply nsmul_atAxes_eq_zero
  intro i hi
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Finset.dvd_prod_of_mem (fun j => addOrderOf (g j)) hi)

lemma exists_tuple_nsmul (g : ℕ → (a.curve E).Point KB) {n : ℕ}
    (hc : ∀ i ∈ t, color i = a) (hg : ∀ i ∈ t, n • g i = 0) :
    ∃ x : pt KB ⟶ E.world, n • x = 0 ∧ ∀ i ∈ t,
      x ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB (g i) :=
  ⟨_, E.nsmul_atAxes_eq_zero hg, fun i hi => E.atAxes_unitRow _ hi (hc i hi)⟩

lemma exists_tuple_torsion (g : ℕ → (a.curve E).Point KB)
    (hc : ∀ i ∈ t, color i = a) (hg : ∀ i ∈ t, IsOfFinAddOrder (g i)) :
    ∃ x : pt KB ⟶ E.world, IsOfFinAddOrder x ∧ ∀ i ∈ t,
      x ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB (g i) :=
  ⟨_, E.atAxes_torsion hg, fun i hi => E.atAxes_unitRow _ hi (hc i hi)⟩

lemma exists_unitRow_torsion (P : (a.curve E).Point KB)
    (hc : color i = a) (hP : IsOfFinAddOrder P) :
    ∃ x : pt KB ⟶ E.world, IsOfFinAddOrder x ∧
      x ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB P := by
  simpa using E.exists_tuple_torsion (t := {i}) (fun _ => P)
    (by simpa using hc) (fun _ _ => hP)

lemma matches_origin (a : Color) (t : Finset ℕ) (v : QRow ℕ) :
    E.Matches a t v 0 (fun _ => 0) := by
  refine ⟨0, (fun _ _ => ?_), ?_⟩ <;> rw [(E.row_additive ..).zero_comp, map_zero]

variable {E} {v w : QRow ℕ} {P Q : (a.curve E).Point KB} {g : ℕ → (a.curve E).Point KB}

/-- A calculation on rows. -/
structure RowHit (E : Curve) (a : Color) (t : Finset ℕ)
    (g : ℕ → (a.curve E).Point KB) (v : QRow ℕ) (P : (a.curve E).Point KB) : Prop where
  integral : v.Integral True (fun _ => a) color
  cols : v.Cols t
  value {x : pt KB ⟶ E.world} :
    (∀ i ∈ t, x ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB (g i)) →
      x ≫ E.row kbI a color v = (a.curve E).points KB P

lemma RowHit.matches (h : E.RowHit a t g v P) (hc : ∀ i ∈ t, color i = a) :
    E.Matches a t v P g :=
  let hx := fun i hi => E.atAxes_unitRow g hi (hc i hi)
  ⟨_, hx, h.value hx⟩

lemma hit (E : Curve) (i : ℕ) (g : ℕ → (a.curve E).Point KB)
    (hi : i ∈ t) (hc : color i = a) :
    E.RowHit a t g (QMat.unitRow i) (g i) := by
  subst a
  exact ⟨QMat.Graded.unitRow i, QMat.cols_unitRow hi, fun hx => hx i hi⟩

namespace RowHit

lemma zero : E.RowHit a t g 0 0 where
  integral := QMat.Graded.zero
  cols := QMat.cols_zero _
  value _ := by rw [row_zero, map_zero, Hom.comp_zero]

lemma add (h : E.RowHit a t g v P) (k : E.RowHit a t g w Q) :
    E.RowHit a t g (v+w) (P+Q) where
  integral := h.integral.add k.integral
  cols := h.cols.add k.cols
  value hx := by rw [row_add _ _ k.integral, Hom.comp_add, h.value hx, k.value hx, map_add]

lemma neg (h : E.RowHit a t g v P) : E.RowHit a t g (-v) (-P) where
  integral := h.integral.neg
  cols := by simpa using h.cols
  value hx := by rw [row_neg _ _ h.integral, Hom.comp_neg, h.value hx, map_neg]

lemma sub (h : E.RowHit a t g v P) (k : E.RowHit a t g w Q) :
    E.RowHit a t g (v-w) (P-Q) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma nsmul (h : E.RowHit a t g v P) (n : ℕ) :
    E.RowHit a t g (n • v) (n • P) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma zsmul (h : E.RowHit a t g v P) (n : ℤ) :
    E.RowHit a t g (n • v) (n • P) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa using (h.nsmul (n+1)).neg

lemma rotate {g : ℕ → aux.Point KB} {P : aux.Point KB}
    (h : E.RowHit .M t g v P) :
    E.RowHit .M t g (QMat.scalar qi * v) (kbRootI.point P) := by
  have hi : qi ∈ Color.M.intCoeff True := (Color.intCoeff_M trivial).symm ▸ qi_mem_qIntI
  refine ⟨(QMat.Graded.scalar hi).mul h.integral, h.cols.mul _, ?_⟩
  intro x hx
  rw [E.row_scalar_mul kbI hi h.integral, ← Category.assoc, h.value hx,
    scalar_same_qi, colorI_some_M]
  exact (kbRootI.points_point P).symm

end RowHit
end OAI.NumberTheory.BSD.RADCOM.Curve
