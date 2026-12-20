/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Band

/-!
# Dominating places

If v includes w (e.g. v groups places including w), `w.reduce` projects from v-reduction
onto w-reduction at the same duration.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob Cut

set_option linter.unusedSectionVars false

variable {W : Coh}

/-- At each duration, v's negative twist is below w's negative twist. -/
@[expose] def Includes (v w : W.Place) : Prop :=
  ∀ ⦃h : ℝ⦄, 0 ≤ h → W.Below (v.line (-h)) (w.line (-h))

variable [W.Strict] {v w z : W.Place} {A B : W.C.Ob} {h k : ℝ}

theorem below_neg_iff_power (p : 0 ≤ h) (q : 0 ≤ k) :
    W.Below (v.line (-h)) (w.line (-k)) ↔ v.power h 1 ≤ w.power k 1 := by
  rw [power, power, incoming_one, incoming_one, (v.below_line_neg p).below_iff (w.below_line_neg q)]

namespace Includes

theorem refl (v : W.Place) : v.Includes v := fun _ _ => (v.isLine _).bundle.below

theorem trans (i : v.Includes w) (j : w.Includes z) : v.Includes z :=
  fun _ p => (i p).trans (j p)

variable (i : v.Includes w)
include i

theorem power_le (p : 0 ≤ h) (A) : v.power h A ≤ w.power h A := by
  rw [← power_one_mul, ← power_one_mul w]
  exact mul_le_mul_left ((below_neg_iff_power p p).mp (i p)) _

theorem ker_reduce_le (p : 0 ≤ h) (A) : (v.reduce h A).ker ≤ (w.reduce h A).ker := by
  rw [ker_reduce, ker_reduce]; exact i.power_le p A

theorem killed (a : w.Killed h A) : v.Killed h A :=
  ⟨a.nonneg, bot_unique ((i.power_le a.nonneg A).trans a.power.le)⟩

variable (p : 0 ≤ h)
include p

theorem killed_red (A) : v.Killed h (w.red h A) :=
  i.killed (w.killed_red p A)

theorem red_red (A) : w.red h (v.red h A) = w.red h A := by
  rw [red_comm, (i.killed_red p A).red_eq]

theorem reduce_reduce (A) : w.reduce h (v.red h A) ⊚ v.reduce h A = w.reduce h A := by
  rwₒ [reduce_comm, (i.killed_red p A).reduce_eq, id_comp]

theorem reduce_on (A) : w.reduce h (v.red h A) :ₒ v.red h A ⟶ w.red h A :=
  ⟨src_reduce .., (w.tgt_reduce ..).trans (i.red_red p A)⟩

theorem reduce_spec {X} (a : W.Reg A X) :
    (w.reduce h (v.red h A)).map (v.spec h A X) = w.spec h A X := by
  rwₒ [a.spec_eq_reduce v p, a.spec_eq_reduce w p, ← map_comp, i.reduce_reduce p]

theorem pos : W.Below (w.line h) (v.line h) := by
  have e := ((v.isLine h).below (i p)).mul (w.isLine h).bundle.below
  rwa [← v.add, add_neg_cancel, v.zero, one_mul, mul_assoc, ← w.add, neg_add_cancel, w.zero, mul_one] at e

omit p

end Includes
end OAI.NumberTheory.BSD.RADCOM.Coh.Place
