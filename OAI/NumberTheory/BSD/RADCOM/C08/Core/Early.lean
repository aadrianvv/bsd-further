/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-! Low- and high-frequency filters. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology Set

namespace Z

variable {G : QGroup}

/-- Filter of phase points of high frequency. -/
def late : Filter (Z G) := comap t atTop

lemma tendsto_t_early : Tendsto (t : Z G → _) early atBot :=
  tendsto_comap

lemma tendsto_R_early : Tendsto (R : Z G → _) early (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_t_early

variable {α : Type*} {f : α → Z G} {l : Filter α}

lemma tendsto_early_iff :
    Tendsto f l early ↔ Tendsto (fun i => (f i).t) l atBot :=
  tendsto_comap_iff

lemma tendsto_late_iff :
    Tendsto f l late ↔ Tendsto (fun i => (f i).t) l atTop :=
  tendsto_comap_iff

lemma tendsto_tau_early : Tendsto (tau : ℝ → Z G) atBot early :=
  tendsto_early_iff.mpr tendsto_id

lemma tendsto_tau_neg_early : Tendsto (fun x => tau (-x) : ℝ → Z G) atTop early :=
  tendsto_tau_early.comp tendsto_neg_atTop_atBot

instance : (early : Filter (Z G)).NeBot := tendsto_tau_early.neBot

instance : (early : Filter (Z G)).IsCountablyGenerated := by
  unfold early
  infer_instance

lemma tendsto_mul_left_early (z : Z G) : Tendsto (z * ·) early early :=
  tendsto_early_iff.mpr (tendsto_atBot_add_const_left _ z.t tendsto_t_early)

lemma tendsto_tau_late : Tendsto (tau : ℝ → Z G) atTop late :=
  tendsto_late_iff.mpr tendsto_id

instance : (late : Filter (Z G)).NeBot := tendsto_tau_late.neBot

instance : (late : Filter (Z G)).IsCountablyGenerated := by
  unfold late
  infer_instance

end Z

namespace Profile

variable {G : QGroup}

lemma eventually_disjoint_support_early (P Q : Profile G) :
    ∀ᶠ z in Z.early, Disjoint P.support (Q.rt z).support := by
  obtain ⟨a, ha⟩ := P.isCompact_closure_support.bddBelow_image Z.continuous_t.continuousOn
  obtain ⟨b, hb⟩ := Q.isCompact_closure_support.bddAbove_image Z.continuous_t.continuousOn
  filter_upwards [Z.tendsto_t_early.eventually (eventually_lt_atBot (a - b))] with z hz
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  have h : a ≤ y.t := ha ⟨y, subset_closure hy, rfl⟩
  have h' : y.t + -z.t ≤ b :=
    hb ⟨y * z⁻¹, subset_closure (show y * z⁻¹ ∈ Q.support from hy'), rfl⟩
  linarith

lemma eventually_disjoint_early (P Q : Profile G) :
    ∀ᶠ z in Z.early, Disjoint P (Q.rt z) := by
  simpa only [disjoint_iff_support_disjoint] using eventually_disjoint_support_early P Q

end Profile
end OAI.NumberTheory.BSD.RADCOM
