/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainRows
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainFlag

/-!
# Flags over a grading specified on a refinement
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain.Refine
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.ShaFiniteness.WProd (get)
open MeasureTheory

variable {L : Type*} [RankLat L] {c d : FChain L} (r : Refine c d)

/-- Scores decreasing per parent. -/
def Anti (s : d.ι → ℝ) : Prop :=
  ∀ ⦃u v⦄, r.parent u = r.parent v → u ≤ v → s v ≤ s u

/-- Flag in the original graded space specified by such scores. -/
def scoreFlag (s : d.ι → ℝ) : F c.Gr :=
  WProd.join fun i => (r.fiber i).flag (s ∘ r.rowsFiber.idx i)

theorem get_scoreFlag (s i) :
    get (r.scoreFlag s) i = (r.fiber i).flag (s ∘ r.rowsFiber.idx i) :=
  congrFun (WProd.get_join _) i

variable {r} {s : d.ι → ℝ}

theorem Rows.anti {g} (w : r.Rows g) (hs : r.Anti s) (i) :
    Antitone (s ∘ w.idx i) :=
  fun _ _ l => hs ((w.parent _ _).trans (w.parent _ _).symm) ((w.mono i).monotone l)

theorem Rows.anti_iff {g} (w : r.Rows g) :
    r.Anti s ↔ ∀ i, Antitone (s ∘ w.idx i) := by
  refine ⟨w.anti, fun h u v e l => ?_⟩
  obtain ⟨j,hj⟩ := w.onto u
  obtain ⟨k,hk⟩ := w.onto' e.symm
  rw [← hj, ← hk]
  exact h _ ((w.mono _).le_iff_le.mp (by rwa [hj,hk]))

namespace Anti

variable (hs : r.Anti s)
include hs

theorem trF_scoreFlag : r.trF (r.scoreFlag s) = d.center s := by
  apply r.rowsFiber.isometry_iter.injective
  refine WProd.get_ext fun i => ?_
  rw [r.rowsFiber.get_iter_trF, r.rowsFiber.get_iter_center, get_scoreFlag]
  exact gradeF_flag (r.rowsFiber.anti hs i)

theorem simple : Simple (r.scoreFlag s) := by
  rw [WProd.simple_get_iff]
  intro i
  rw [get_scoreFlag]
  exact simple_flag (r.rowsFiber.anti hs i)

theorem simpleOn {D : Set L} (h : ∀ u, d.Edge u → u ∈ D) :
    SimpleOn (c.grOn D) (r.scoreFlag s) := by
  refine ⟨hs.simple, fun t i => h _ (r.rowsFiber.edge i ?_)⟩
  rw [← WProd.cut_get, get_scoreFlag]
  exact edge_cut_flag (r.rowsFiber.anti hs i) t

theorem size_scoreFlag_sq : size (r.scoreFlag s) ^ 2 = ∑ u, d.mass u * s u ^ 2 :=
  calc
    _ = size (r.trF (r.scoreFlag s)) ^ 2 :=
      ((r.grade_tr.size_pushF_sq _).trans (one_mul _)).symm
    _ = _ := by rw [hs.trF_scoreFlag, size_center_sq]

theorem pair_scoreFlag (x : F c.Gr) :
    pair x (r.scoreFlag s) = pair (r.trF x) (d.center s) := by
  rw [← r.rowsFiber.pair_iter, RProd.pair_get, RProd.pair_get]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_scoreFlag, r.rowsFiber.get_iter_trF, r.rowsFiber.get_iter_center]
  exact pair_flag_gradeF (r.rowsFiber.anti hs i) _

/-- Layer formula in the product degree convention: sum of layer integrals per parent,
for endpoint difference function `f(U) - f(parent.lo)`. -/
theorem sum_integral_layer {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (f : L → A) :
    ∑ i, (∫ t, ((f (cut (get (r.scoreFlag s) i) t).val - f (c.lo i)) -
        if t ≤ 0 then f (c.hi i) - f (c.lo i) else 0)) =
      ∑ u, s u • (f (d.hi u) - f (d.lo u)) := by
  rw [r.rowsFiber.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_scoreFlag]
  refine (integral_layer_flag (r.rowsFiber.anti hs i) (f := fun u => f u.val - f (c.lo i))
    (sub_self _)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_sub_sub_cancel_right]
  rfl

end Anti

theorem Rows.get_scoreFlag {g} (w : r.Rows g) (hs : r.Anti s) (i) :
    get (r.scoreFlag s) i = (g i).flag (s ∘ w.idx i) := by
  symm
  refine flag_eq_of_grade (w.anti hs i) ?_
  rw [← w.get_iter_trF, hs.trF_scoreFlag, w.get_iter_center]

end OAI.NumberTheory.BSD.RADCOM.FChain.Refine

namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

/-! ## Trivial grading -/

variable {L : Type*} [RankLat L] (c : FChain L)

def IsTrivial : Prop := ∀ ⦃u⦄, c.Edge u → u = ⊥ ∨ u = ⊤

namespace IsTrivial
variable {c} (h : c.IsTrivial)
include h

theorem aligned (U : L) : c.Aligned U := by
  intro u e
  rcases h e with rfl|rfl
  · exact .inl bot_le
  · exact .inr le_top

theorem canCat (U : c.Gr) : c.CanCat U := by
  intro i j l
  rcases h (c.edge_hi i) with b|t
  · left
    refine Subtype.ext ((U i).2.2.antisymm ?_)
    exact b.trans_le bot_le
  · right
    refine Subtype.ext (le_antisymm ?_ (U j).2.1)
    exact le_top.trans (t.ge.trans (c.disjoint l))

/-- Trivial grading is isomorphic to original. -/
def iso (h : c.IsTrivial) : RIso L c.Gr where
  toOrderIso := {
    toFun := c.grade
    invFun := c.cat
    left_inv u := (h.aligned u).cat_grade
    right_inv v := (h.canCat v).grade_cat
    map_rel_iff' := by
      intro u v
      refine ⟨fun k => ?_, fun k => c.push_grade.mono k⟩
      rw [← (h.aligned u).cat_grade, ← (h.aligned v).cat_grade]
      exact c.cat_mono k
  }
  len_eq := c.len_grade

end IsTrivial
end OAI.NumberTheory.BSD.RADCOM.FChain
