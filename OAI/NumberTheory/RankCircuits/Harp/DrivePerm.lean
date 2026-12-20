/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: Ukulele. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Drive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

def permActor (f : HPerm (Actor z.E)) : z.Z.Aut := z.driveActor (z.k.pm f)

@[legal] theorem legal_permActor : Legal z.permActor := by unfold permActor; legal

@[simp] theorem permActor_one : z.permActor 1 = 1 := by
  rw [permActor,NF.pm_one,driveActor_one]

theorem permActor_mul (f g) : z.permActor (f*g) = z.permActor f * z.permActor g := by
  rw [permActor,NF.pm_mul]
  exact z.driveActor_mul (NF.audition_pm ..) (NF.audition_pm ..)

theorem permActor_inv (f) : z.permActor f⁻¹ = (z.permActor f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← permActor_mul,inv_mul_cancel,permActor_one])

/-- Motion by marker-group action on Sharp. -/
def motion (s : Move) := z.permActor (moveActor z.E s)

@[legal] theorem legal_motion : Legal z.motion := by unfold motion; legal

@[simp] theorem motion_one : z.motion 1 = 1 := by simp [motion,moveActor_one]

theorem motion_mul (s t) : z.motion (s*t) = z.motion s * z.motion t := by
  simp [motion,moveActor_mul,permActor_mul]

end OAI.NumberTheory.RankCircuits.Archive
