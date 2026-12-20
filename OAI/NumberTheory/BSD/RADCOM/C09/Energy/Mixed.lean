/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Quaternionic moment of a profile
-/

@[expose] public section

noncomputable section

open scoped Quaternion
open MeasureTheory Filter

namespace OAI.NumberTheory.BSD.RADCOM.Profile

variable {G : QGroup} (P Q : Profile G)

/-- Mixed entry. -/
def q : ℍ := ∫ z, P z • z.s ∂kappa G

/-- Amplitude moment (square-root-rate weighted mass). -/
def amp : ℝ := ∫ z, P z * ‖z.s‖ ∂kappa G

lemma integrable_amp : Integrable (fun z => P z * ‖z.s‖) (kappa G) := by
  simp_rw [mul_comm (P _) _]
  exact (P.weight (fun z => ‖z.s‖) Z.continuous_s.norm (fun _ => norm_nonneg _)).integrable

lemma integrable_q : Integrable (fun z => P z • z.s) (kappa G) :=
  P.integrable_amp.mono' (P.measurable.aestronglyMeasurable.smul
    Z.continuous_s.aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_of_nonneg (P.nonneg z)])

@[simp] lemma q_zero : (0 : Profile G).q = 0 := by simp [q]

@[simp] lemma q_add : (P+Q).q = P.q + Q.q := by
  simp only [q, add_apply, add_smul]
  exact integral_add P.integrable_q Q.integrable_q

@[simp] lemma amp_zero : (0 : Profile G).amp = 0 := by simp [amp]

@[simp] lemma amp_add : (P+Q).amp = P.amp + Q.amp := by
  simp only [amp, add_apply, add_mul]
  exact integral_add P.integrable_amp Q.integrable_amp

end OAI.NumberTheory.BSD.RADCOM.Profile
