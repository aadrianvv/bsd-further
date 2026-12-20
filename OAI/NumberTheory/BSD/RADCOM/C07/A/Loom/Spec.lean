/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetSpec
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Spec

/-!
# Specialization of mixed events
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Loom

universe u
variable {W : Coh} [W.Here] {Λ : Type u} {Ps : GoodSet} {sh : Shape} {m : Pairing Λ}
  {l : Loom W Λ} {B A : Box} {w : ℝ} {p : Nat.Primes} {d : ℝ}

theorem carries_spec (sh : Shape) (b : W.Bundle (l.obj B w)) (p : Nat.Primes) (hd : 0 ≤ d) :
    (l.net B w).Carries (l.locNet B w p d) B sh ((W.place p).spec d (l.obj B w)) where
  lo := (W.place p).spec_bot hd b
  hi := (W.place p).spec_full hd b
  box _ _ := rfl
  y _ _ _ _ := rfl
  z _ _ _ _ := rfl

namespace Law

variable [Infinite Λ] (h : l.Law Ps sh m)
  (b : W.Bundle (l.obj B w)) (hp : p ∈ Ps) (hd : 0 ≤ d)
include h b hp hd

theorem spec_anyRect {R : Rect Λ} (hr : R.Valid B sh.axes) :
    (W.place p).spec d (l.obj B w) ((l.net B w).anyRect R) =
      (l.locNet B w p d).anyRect R :=
  (h.generic B w).spec_anyRect (h.loc B w hp hd).toUniform
    (carries_spec sh b p hd) (Coh.monoScaleOn_spec p hd b) hr

variable [PairedThm.{u,1}]

theorem spec_event {e : Event} (he : e.Valid B m.s) :
    (W.place p).spec d (l.obj B w) ((l.net B w).event B m e) =
      (l.locNet B w p d).event B m e :=
  (h.generic B w).spec_event (h.loc B w hp hd)
    (carries_spec sh b p hd) (Coh.monoScaleOn_spec p hd b) he

end Law
end OAI.NumberTheory.BSD.RADCOM.Cones.Loom
