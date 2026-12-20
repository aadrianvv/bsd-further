/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Packet

/-!
# Profiles of waves and packets

No assumption on the phase group needed here (moment identities in a separate module).
-/

@[expose] public section

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter Set
open scoped RealInnerProductSpace

lemma inner_right_mul (x y z : ℍ) : ⟪x * z, y⟫ = ⟪x, y * star z⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]

lemma inner_star (x y : ℍ) : ⟪star x, y⟫ = ⟪x, star y⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, ← star_mul, Quaternion.re_star, star_star,
    Quaternion.re_mul, Quaternion.re_mul]
  ring

namespace Wave

variable (w : Wave)

/-- Interval of frequencies. -/
def I : Set ℝ := Ioo w.left w.right

lemma isOpen_I : IsOpen w.I := isOpen_Ioo

lemma measurableSet_I : MeasurableSet w.I := w.isOpen_I.measurableSet

variable {G : QGroup}

/-- Angular numerator. -/
def harmonic (x : G) : ℝ := w.b + 4 * ⟪(x : ℍ), w.q⟫

@[fun_prop] lemma continuous_harmonic : Continuous (w.harmonic (G := G)) := by
  unfold harmonic; fun_prop

lemma harmonic_bounds (x : G) :
    w.b/2 ≤ w.harmonic x ∧ w.harmonic x ≤ 3*w.b/2 := by
  have h := abs_le.mp (abs_real_inner_le_norm (x : ℍ) w.q)
  rw [QGroup.norm_coe, one_mul] at h
  unfold harmonic
  constructor <;> linarith [w.amp]


lemma harmonic_nonneg (x : G) : 0 ≤ w.harmonic x :=
  (div_nonneg w.b_nonneg (by norm_num)).trans (w.harmonic_bounds x).1

/-- Wave formula before the interval cutoff. -/
def density (z : Z G) : ℝ := Real.exp (-z.t/2) * w.harmonic z.g / w.L

@[fun_prop] lemma continuous_density : Continuous (w.density (G := G)) := by
  unfold density; fun_prop

lemma density_nonneg (z : Z G) : 0 ≤ w.density z :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (w.harmonic_nonneg _)) w.L_pos.le

def profile (H : QGroup) (u : Wave) : Profile H where
  toFun := (Z.t ⁻¹' u.I).indicator u.density
  nonneg := indicator_nonneg (fun z _ => u.density_nonneg z)
  measurable := u.continuous_density.measurable.indicator (Z.measurable_t u.measurableSet_I)
  bddAbove := by
    obtain ⟨b,hb⟩ :=
      (Z.isCompact_t (G := H) (S := Icc u.left u.right) isCompact_Icc).bddAbove_image
        u.continuous_density.continuousOn
    refine Profile.bddAbove_of_le (max 0 b) fun z => ?_
    by_cases h : z ∈ Z.t ⁻¹' u.I
    · rw [indicator_of_mem h]
      exact le_sup_of_le_right (hb ⟨z, Ioo_subset_Icc_self h, rfl⟩)
    · rw [indicator_of_notMem h]; exact le_max_left ..
  hasCompactSupport :=
    .of_support_subset_isCompact (Z.isCompact_t isCompact_Icc)
      (support_indicator_subset.trans
        (preimage_mono (show u.I ⊆ Icc _ _ from Ioo_subset_Icc_self)))


lemma profile_of_mem {z : Z G} (h : z.t ∈ w.I) : w.profile G z = w.density z :=
  indicator_of_mem (show z ∈ Z.t ⁻¹' w.I from h) _

lemma profile_of_notMem {z : Z G} (h : z.t ∉ w.I) : w.profile G z = 0 :=
  indicator_of_notMem (show z ∉ Z.t ⁻¹' w.I from h) _

lemma lsc_profile (H : QGroup) : (w.profile H).Lsc := by
  intro z b h
  change b < w.profile H z at h
  by_cases hz : z.t ∈ w.I
  · rw [profile_of_mem w hz] at h
    filter_upwards [Z.continuous_t.continuousAt (w.isOpen_I.mem_nhds hz),
      w.continuous_density.continuousAt (lt_mem_nhds h)] with x hx hx'
    change b < w.profile H x
    rw [profile_of_mem w hx]
    exact hx'
  · rw [profile_of_notMem w hz] at h
    exact Eventually.of_forall fun x => h.trans_le ((w.profile H).nonneg x)

@[simp] lemma harmonic_star (x : G) :
    (star w).harmonic x = w.harmonic (x⁻¹) := by
  rw [harmonic, harmonic, b_star, q_star, QGroup.coe_inv, QGroup.inv_coe_eq_star, inner_star]

lemma density_star (z : Z G) :
    (star w).density z = z⁻¹.R * w.density z⁻¹ := by
  rw [density, density, L_star, harmonic_star, Z.R, Z.t_inv, Z.g_inv, ← mul_div_assoc,
    ← mul_assoc, ← Real.exp_add]
  ring_nf


@[simp] lemma profile_star (H : QGroup) :
    (star w).profile H = (w.profile H).rev := by
  ext z
  rw [Profile.rev_apply]
  have h : z.t ∈ (star w).I ↔ z⁻¹.t ∈ w.I := by
    rw [I, I, Z.t_inv, left_star, right_star, mem_Ioo, mem_Ioo, neg_lt, lt_neg, and_comm]
  by_cases hm : z.t ∈ (star w).I
  · rw [profile_of_mem _ hm, profile_of_mem _ (h.mp hm), density_star]
  · rw [profile_of_notMem _ hm, profile_of_notMem _ (h.not.mp hm), mul_zero]

lemma harmonic_rt (y : Z G) (x : G) :
    (w.rt y).harmonic x = Real.exp (y.t/2) * w.harmonic (x * y.g⁻¹) := by
  rw [harmonic, harmonic, b_rt, q_rt, Z.s, mul_smul_comm, inner_smul_right,
    show ((x * y.g⁻¹ : G) : ℍ) = (x : ℍ) * ((y.g⁻¹ : G) : ℍ) by rfl,
    QGroup.coe_inv, QGroup.inv_coe_eq_star, inner_right_mul, star_star]
  ring

lemma density_rt (y z : Z G) :
    (w.rt y).density z = w.density (z * y⁻¹) := by
  rw [density, density, harmonic_rt, L_rt, Z.g_mul, Z.g_inv, Z.t_mul, Z.t_inv,
    ← mul_assoc, ← Real.exp_add]
  ring_nf

@[simp] lemma profile_rt (y : Z G) :
    (w.rt y).profile G = (w.profile G).rt y := by
  ext z
  rw [Profile.rt_apply]
  have h : z.t ∈ (w.rt y).I ↔ (z * y⁻¹).t ∈ w.I := by
    rw [I, I, Z.t_mul, Z.t_inv, left_rt, right_rt, mem_Ioo, mem_Ioo,
      ← sub_eq_add_neg, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  by_cases hm : z.t ∈ (w.rt y).I
  · rw [profile_of_mem _ hm, profile_of_mem _ (h.mp hm), density_rt]
  · rw [profile_of_notMem _ hm, profile_of_notMem _ (h.not.mp hm)]

end Wave

namespace Packet

variable (G : QGroup)

/-- Profile of a packet. -/
def profile : Packet → Profile G := fold (Wave.profile G)

@[simp] lemma profile_zero : profile G 0 = 0 := fold_zero _

@[simp] lemma profile_packet (w : Wave) : w.packet.profile G = w.profile G :=
  fold_packet _ _

@[simp] lemma profile_add (p t : Packet) :
    (p+t).profile G = p.profile G + t.profile G := fold_add _ _ _


lemma lsc_profile (p : Packet) : (p.profile G).Lsc := by
  induction p with
  | zero =>
    rw [profile_zero]
    exact lowerSemicontinuous_const
  | wave w =>
    rw [profile_packet]
    exact w.lsc_profile G
  | add p q ih jh =>
    rw [profile_add]
    exact LowerSemicontinuous.add ih jh

@[simp] lemma profile_star (p : Packet) : (star p).profile G = (p.profile G).rev := by
  induction p <;> simp [*]

@[simp] lemma profile_rt (p : Packet) (y : Z G) :
    (p.rt y).profile G = (p.profile G).rt y := by
  induction p with
  | zero => ext; simp
  | wave w => simp
  | add p q ih jh => ext; simp [ih, jh]

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
