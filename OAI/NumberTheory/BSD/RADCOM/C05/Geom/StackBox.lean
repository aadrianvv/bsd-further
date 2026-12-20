/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackMask
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# Direct sums of flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}
variable [C.Length] [C.Complete]
open scoped unitInterval

section
variable [Fintype ι] (s : C.Stack ι)

/-- Product of cut lattices on summands. -/
abbrev Gr := WProd (fun i => Set.Iic (s.part i).full) (fun _ => ⟨1, one_pos⟩)

def ungrade (U : s.Gr) : Set.Iic s.total.full :=
  ⟨s.box (fun i => U i), s.box_le_full _⟩

theorem embed_ungrade : Embed 1 s.ungrade where
  nonneg := zero_le_one
  top := Subtype.ext s.box_full
  mono := fun _ _ h => show (s.box _ : C.Cut) ≤ s.box _ from s.box_mono h
  len_eq U := by
    rw [WProd.len_eq]
    change len (s.box (fun i => U i)) = _
    rw [s.len_box (fun i => (U i).2)]
    simp only [one_mul]
    rfl
  inf U V := Subtype.ext (s.box_inf (fun i => U i) (fun i => V i))

variable (x y : ∀ i, (s.part i).Flag)

theorem boxFlag_eq_push :
    s.boxFlag x = pushF s.ungrade (WProd.join x) :=
  Ob.ofCuts_eq fun t => by
    rw [atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
    rfl

theorem pair_boxFlag :
    pair (s.boxFlag x) (s.boxFlag y) = ∑ i, pair (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.pair_pushF, WProd.pair_get]
  simp

theorem gap_boxFlag : gap (s.boxFlag x) (s.boxFlag y) = ∑ i, gap (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.gap_pushF, WProd.gap_get]
  simp

theorem dist_boxFlag_sq :
    dist (s.boxFlag x) (s.boxFlag y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.dist_pushF_sq, WProd.dist_sq_get]
  simp

theorem pushF_ungrade (z : F s.Gr) :
    pushF s.ungrade z = s.boxFlag (WProd.get z) := by
  rw [boxFlag_eq_push, WProd.join_get]

end

variable [Finite ι] (s : C.Stack ι) (x y : ∀ i, (s.part i).Flag)

theorem atCut_boxFlag (t : ℝ) :
    (s.boxFlag x).atCut t = s.box fun i => (x i).atCut t := by
  let := Fintype.ofFinite ι
  rw [boxFlag_eq_push, atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
  rfl

theorem boxFlag_dil (a : ℝ) :
    s.boxFlag (fun i => dil a (x i)) = dil a (s.boxFlag x) := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x,
    ← s.embed_ungrade.toPush.pushF_dil, pushF_ungrade]
  congr 1; funext; simp

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
