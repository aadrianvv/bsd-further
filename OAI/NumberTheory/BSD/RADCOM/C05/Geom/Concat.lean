/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer
public import OAI.NumberTheory.ShaFiniteness.Flags.Lives

/-!
# Concatenation, an isometric inverse to grading on aligned flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Filter Topology

variable {L : Type*} [RankLat L] (c : FChain L)

theorem aligned_bot : c.Aligned ⊥ := c.edge_bot.aligned
theorem aligned_top : c.Aligned ⊤ := c.edge_top.aligned

theorem grade_apply_of_lo {i} {U : L} (h : U ≤ c.lo i) : c.grade U i = ⊥ :=
  layerCut_of_lo _ _ h
theorem grade_apply_of_hi {i} {U : L} (h : c.hi i ≤ U) : c.grade U i = ⊤ :=
  layerCut_of_hi _ _ h

namespace Aligned

variable {c} {U : L}

theorem canCat (h : c.Aligned U) : c.CanCat (c.grade U) := fun i j ij => by
  rcases h (c.edge_hi i) with r|l
  · exact .inl (c.grade_apply_of_hi r)
  · exact .inr (c.grade_apply_of_lo (l.trans (c.disjoint ij)))

theorem grade_inf (h : c.Aligned U) (V : L) :
    c.grade (U ⊓ V) = c.grade U ⊓ c.grade V := by
  apply WProd.ext
  intro i
  rw [WProd.inf_apply]
  rcases h (c.edge_lo i) with l|b
  swap
  · rw [c.grade_apply_of_lo (inf_le_left.trans b), c.grade_apply_of_lo b, bot_inf_eq]
  rcases h (c.edge_hi i) with t|r
  · rw [c.grade_apply_of_hi t, top_inf_eq]
    refine Subtype.ext ?_
    rw [grade_apply, grade_apply, coe_layerCut, coe_layerCut, ← inf_assoc,
        inf_eq_left.mpr t]
  · let u : c.Layer i := ⟨U,l,r⟩
    change layerCut _ _ ((u : L) ⊓ V) = layerCut _ _ (u : L) ⊓ layerCut _ _ V
    rw [inf_comm (u : L), layerCut_inf, layerCut_self, inf_comm]

theorem gap_grade (h : c.Aligned U) (V : L) :
    gap (c.grade U) (c.grade V) = gap U V := by
  rw [gap, gap, ← h.grade_inf, len_grade, len_grade]

theorem gap_grade' (h : c.Aligned U) (V : L) :
    gap (c.grade V) (c.grade U) = gap V U := by
  rw [gap, gap, inf_comm, ← h.grade_inf, len_grade, len_grade, inf_comm]

theorem dist_grade (h : c.Aligned U) (V : L) :
    dist (c.grade U) (c.grade V) = dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, h.gap_grade, h.gap_grade']

theorem unique (h : c.Aligned U) {V : L} (e : c.grade U = c.grade V) : U = V :=
  dist_eq_zero.mp (by rw [← h.dist_grade, e, dist_self])

end Aligned

theorem cat_mono : Monotone c.cat := by
  intro U V h
  refine iSup_mono fun i => iSup_le fun u => le_iSup_of_le ?_ (show (U i : L) ≤ V i from h i)
  exact fun v => u (bot_unique ((h i).trans v.le))

theorem cat_bot : c.cat ⊥ = ⊥ :=
  bot_unique (iSup_le fun _ => iSup_le fun h => (h rfl).elim)

theorem cat_cases (U : c.Gr) : U = ⊥ ∨
    ∃ i, U i ≠ ⊥ ∧ c.cat U = U i ∧ ∀ j, i < j → U j = ⊥ := by
  classical
  by_cases b : ∀ i, U i = ⊥
  · exact .inl (WProd.ext b)
  obtain ⟨k,hk⟩ := not_forall.mp b
  obtain ⟨i,h,m⟩ := Finset.exists_max_image {i | U i ≠ ⊥} (fun i => i)
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h m
  right
  refine ⟨i, h, le_antisymm ?_ (le_iSup_of_le i (le_iSup_of_le h le_rfl)), ?_⟩
  · refine iSup_le fun j => iSup_le fun a => ?_
    rcases (m j a).eq_or_lt with rfl|l
    · exact le_rfl
    · exact (U j).2.2.trans ((c.disjoint l).trans (U i).2.1)
  · exact fun j g => of_not_not fun a => g.not_ge (m j a)

theorem aligned_cat (U : c.Gr) : c.Aligned (c.cat U) := by
  rcases c.cat_cases U with rfl|⟨i,_,e,_⟩
  · rw [cat_bot]; exact c.aligned_bot
  · rw [e]; exact aligned_of_mem (U i).2.1 (U i).2.2

theorem CanCat.grade_cat {c : FChain L} {U : c.Gr} (h : c.CanCat U) :
    c.grade (c.cat U) = U := by
  rcases c.cat_cases U with rfl|⟨i,ne,e,k⟩
  · rw [cat_bot, grade_bot]
  rw [e]
  refine WProd.ext fun j => ?_
  rcases lt_trichotomy j i with l|rfl|g
  · exact (c.grade_apply_of_hi ((c.disjoint l).trans (U i).2.1)).trans
      ((h j i l).resolve_right ne).symm
  · exact layerCut_self ..
  · exact (c.grade_apply_of_lo ((U i).2.2.trans (c.disjoint g))).trans (k j g).symm

theorem Aligned.cat_grade {c : FChain L} {U : L} (h : c.Aligned U) :
    c.cat (c.grade U) = U :=
  (h.unique h.canCat.grade_cat.symm).symm

theorem canCat_grade {U : L} : c.CanCat (c.grade U) ↔ c.Aligned U := by
  refine ⟨fun h => ?_, Aligned.canCat⟩
  exact ((c.aligned_cat _).unique h.grade_cat) ▸ c.aligned_cat (c.grade U)

theorem CanCat.dist_cat {c : FChain L} {U V : c.Gr} (h : c.CanCat U) (k : c.CanCat V) :
    dist (c.cat U) (c.cat V) = dist U V := by
  rw [← (c.aligned_cat U).dist_grade, h.grade_cat, k.grade_cat]

theorem CanCat.len_cat {c : FChain L} {U : c.Gr} (h : c.CanCat U) :
    len (c.cat U) = len U := by rw [← c.len_grade, h.grade_cat]

/-- Complete sublattice of aligned cuts. -/
def alignedLattice : CompleteSublattice L :=
  .ofClosed {u | c.Aligned u} c.aligned_bot c.aligned_top
    (fun _ _ => Aligned.sup) (fun _ _ => Aligned.inf) (by
      unfold Aligned
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        (isClosed_le continuous_const continuous_id).union
          (isClosed_le continuous_id continuous_const))

/-! ## Flags -/

namespace AlignedF
variable {c} {x y : F L}

theorem lives (h : c.AlignedF x) : Lives c.alignedLattice x := h

theorem shift (h : c.AlignedF x) (s : ℝ) : c.AlignedF (shift x s) :=
  h.lives.shift _

theorem gradeF_inf (h : c.AlignedF x) (y : F L) :
    c.gradeF (x ⊓ y) = c.gradeF x ⊓ c.gradeF y := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, cut_inf, cut_inf, cut_gradeF, cut_gradeF]
  exact (h t).grade_inf _

theorem gap_gradeF' (h : c.AlignedF x) (y : F L) :
    gap (c.gradeF y) (c.gradeF x) = gap y x := by
  rw [gap, gap, inf_comm, ← h.gradeF_inf, len_gradeF, len_gradeF, inf_comm]

theorem displ_gradeF (h : c.AlignedF x) (y : F L) :
    displ (c.gradeF x) (c.gradeF y) = displ x y := by
  refine displ_unique (displ_int ..) fun s => ?_
  rw [displ_call, call, call, ← gradeF_shift]
  exact (h.shift _).gap_gradeF' _

theorem dist_gradeF (h : c.AlignedF x) (y : F L) :
    dist (c.gradeF x) (c.gradeF y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← displ_second (bt_tight _) (bt_tight _), h.displ_gradeF,
      displ_second (bt_tight _) (bt_tight _)]

theorem pair_gradeF (h : c.AlignedF x) (y : F L) :
    pair (c.gradeF x) (c.gradeF y) = pair x y := by
  rw [pair, pair, h.dist_gradeF, size_gradeF, size_gradeF]

theorem unique (h : c.AlignedF x) (e : c.gradeF x = c.gradeF y) : x = y :=
  dist_eq_zero.mp (by rw [← h.dist_gradeF, e, dist_self])

end AlignedF

theorem canCatF_gradeF {x} : c.CanCatF (c.gradeF x) ↔ c.AlignedF x := by
  simp only [CanCatF, AlignedF, cut_gradeF, canCat_grade]

namespace CanCatF
variable {c} {x y : F c.Gr}

theorem isFil (h : c.CanCatF x) : IsFil (fun t => c.cat (cut x t)) := by
  refine ⟨c.cat_mono.comp_antitone (isFil_cut x).anti, fun t => ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact (tendsto_iff_dist_tendsto_zero.mp ((isFil_cut x).left t)).congr
      fun s => ((h s).dist_cat (h t)).symm
  · have e (t) : tailLen (fun s => c.cat (cut x s)) t = tailLen (cut x) t := by
      unfold tailLen
      rw [(h t).len_cat, ← c.total_gr]
      rfl
    simp_rw [e]
    exact (isFil_cut x).tail

theorem cut_catF (h : c.CanCatF x) (t : ℝ) : cut (c.catF x) t = c.cat (cut x t) :=
  congrFun (cut_assemble h.isFil) t

theorem gradeF_catF (h : c.CanCatF x) : c.gradeF (c.catF x) = x := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, h.cut_catF]
  exact (h t).grade_cat

theorem alignedF_catF (h : c.CanCatF x) : c.AlignedF (c.catF x) :=
  c.canCatF_gradeF.mp (by rwa [h.gradeF_catF])

theorem size_catF (h : c.CanCatF x) : size (c.catF x) = size x := by
  rw [← c.size_gradeF, h.gradeF_catF]

theorem pair_catF (h : c.CanCatF x) (z : F L) :
    pair (c.catF x) z = pair x (c.gradeF z) := by
  rw [← h.alignedF_catF.pair_gradeF, h.gradeF_catF]

theorem pair_catF_catF (h : c.CanCatF x) (k : c.CanCatF y) :
    pair (c.catF x) (c.catF y) = pair x y := by rw [h.pair_catF, k.gradeF_catF]

theorem dist_catF (h : c.CanCatF x) (z : F L) :
    dist (c.catF x) z = dist x (c.gradeF z) := by
  rw [← h.alignedF_catF.dist_gradeF, h.gradeF_catF]

theorem dist_catF_catF (h : c.CanCatF x) (k : c.CanCatF y) :
    dist (c.catF x) (c.catF y) = dist x y := by rw [h.dist_catF, k.gradeF_catF]

theorem simple_catF (h : c.CanCatF x) (hx : Simple x) : Simple (c.catF x) :=
  (hx.finite.image c.cat).subset (by
    rintro _ ⟨t,rfl⟩
    exact ⟨cut x t, ⟨t,rfl⟩, (h.cut_catF t).symm⟩)

end CanCatF

variable {c}

theorem cat_mem {D : Set L} (bot : ⊥ ∈ D) {U} (h : U ∈ c.grOn D) : c.cat U ∈ D := by
  rcases c.cat_cases U with rfl|⟨i,_,e,_⟩
  · rwa [cat_bot]
  · rw [e]; exact h i

end OAI.NumberTheory.BSD.RADCOM.FChain
