/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Coupons
public import OAI.NumberTheory.RankCircuits.Spectral.Drop
public import OAI.NumberTheory.RankCircuits.Spectral.Test
public import OAI.NumberTheory.RankCircuits.Spectral.Stacks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env} {X C : Type*}

def dewCell (J : Job E) (s : X → Grid J.d) :=
  cell (fun x => E.T.zeta ((s x).val + J.b))

/-- A graded coupon with colors. -/
def ColoredDraw (J : Job E) (c : X → C) (s t : X → Grid J.d)
    (d e m n : ℕ) (u : X → J.K) : Prop :=
  ∃ a b, Draw (J.incl ∘ u)
    (series E.T d a (fun x => (s x).val.up) *
      series E.T e b (fun x => (t x).val.up) * pull c ⊤)
    (dewCell J s ⊔ dewCell J t) m n

theorem dewCell_eq (J : Job E) (s : X → Grid J.d) :
    dewCell J s = cell (J.incl ∘ (J.drop ∘ s)) := by
  have e : J.incl ∘ (J.drop ∘ s) =
      (fun x => E.T.zeta ((s x).val + J.b)) + J.incl J.float • (1 : X → ℂ) := by
    funext; simp [J.incl_drop]
  rw [e]
  unfold dewCell
  generalize (fun x => E.T.zeta ((s x).val + J.b)) = f, J.incl J.float = z
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.insert_subset (one_mem_cell _) ?_)
    apply Set.singleton_subset_iff.mpr
    have h := (cell (f + z • 1)).sub_mem (mem_cell _) ((cell _).smul_mem z (one_mem_cell _))
    rwa [add_sub_cancel_right] at h
  · refine Submodule.span_le.mpr (Set.insert_subset (one_mem_cell _) ?_)
    exact Set.singleton_subset_iff.mpr ((cell f).add_mem (mem_cell f) ((cell f).smul_mem z (one_mem_cell f)))

theorem ColoredDraw.unary {J : Job E} {s : X → Grid J.d}
    {d : ℕ} {a : Z} {u : X → J.K}
    (h : Below (cell (J.incl ∘ u)) (series E.T d a (fun x => (s x).val.up)))
    (c : X → C) (t : X → Grid J.d) :
    ColoredDraw J c s t d 0 0 0 u := by
  refine ⟨a, 0, Draw.zero_zero.mpr (h.trans (Below.of_le ?_))⟩
  rw [Nat.cast_zero, series_zero,mul_one]
  exact le_trans (mul_one _).symm.le (mul_le_mul' le_rfl ((map_one (pull c)).symm.le.trans
    (pull_mono _ le_top)))

theorem Test.draw_smul {J : Job E} (T : Test J) (c : X → C) (s t : X → Grid J.d)
    (a : ℤ) :
    ColoredDraw J c s t (2*a.natAbs^2) 0 0 0 (T.read ∘ (a • s)) := by
  have read := T.reads (a • s) (fun x => a • (s x).val.up) (fun x => by rw [map_zsmul,pr_up]; rfl)
  apply ColoredDraw.unary (a := a • T.label)
  have cast : ((2*a.natAbs^2:ℕ) : ℤ) = a^2*2 := by simp [mul_comm]
  rw [cast]
  apply (read.below).trans (Below.of_le ?_)
  intro v hv
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hv
  exact mem_series_of (hf.pull a) _

/-- Atlas word index. -/
abbrev Pages (X : Type*) (a b m : ℕ) :=
  (((Fin (a+1) × Fin 2) × (Fin (b+1) × Fin 2)) × X) × PairBound m

variable {J : Job E}

/-- Axis words with helper letter. -/
def column (s : X → Grid J.d) (T H : Test J) (a : ℕ) :=
  overlays (fun i : Fin (a+1) => (T.read ∘ s)^i.val) (fun i : Fin 2 => (H.read ∘ s)^i.val)

/-- Dew words with a total degree bound. -/
def dewPair (s t : X → Grid J.d) (m : ℕ) (p : PairBound m) :=
  (J.drop ∘ s) ^ p.val.1.val * (J.drop ∘ t) ^ p.val.2.val

/-- Words to read both sides of a colored coupon, with differing dew budgets. -/
def atlas (c : X → C) (s t : X → Grid J.d) (T H U G : Test J) (a b m : ℕ) :
    Pages X a b m → X → J.K :=
  overlays (overlays (overlays (column s T H a) (column t U G b)) (patches _ c)) (dewPair s t m)

variable [Finite X]

theorem column_cover (s : X → Grid J.d) {T H : Test J}
    (ne : pr H.label ≠ pr T.label)
    {a d : ℕ} (gap : d ≤ 2*a) (z : Z) :
    Below (series E.T d z (fun x => (s x).val.up)) (sheets J.incl (column s T H a)) := by
  apply ((T.reads s _ (fun _ => pr_up _)).cover (H.reads s _ (fun _ => pr_up _)) ne
    (show (d : ℤ) ≤ 2*(a : ℤ) by exact_mod_cast gap)).trans
  apply Below.of_le
  rw [column,sheets_overlays]
  have h := cell_pow_le_sheets J.incl (H.read ∘ s) 1
  rw [pow_one] at h
  exact mul_le_mul' (cell_pow_le_sheets ..) h

end OAI.NumberTheory.RankCircuits.Spectral
