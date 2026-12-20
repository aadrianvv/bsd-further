/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Local lengths and Euler polynomials

* EP interpolation for `LocLen`.
* Degree-tuning on torsion, killed objects etc.
* If a place exists, strict part of degree charge = torsion on objects,
  by shifting a bundle quotient. Hence tuning for `W.charge.loc`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} {C : Sheet}

lemma Sheet.LocLen.additiveOn (ℓ : C.LocLen) :
    Pen.AdditiveOn (fun X => ℓ.Local X.full) ℓ.obj where
  zero := ℓ.local_zero
  plus hx hy := hx.plus hy
  kernel m e h _ := ℓ.local_of_mono m (e.mid.symm ▸ h)
  shortExact e _ h _ := e.mid.symm ▸ (ℓ.shortExact e (e.mid ▸ h)).symm

namespace Coh

namespace Place
variable {W : Coh} [W.Strict] (v : W.Place)

lemma kClosed_killed {r : ℝ} (hr : 0 ≤ r) : Pen.KClosed (v.Killed r) where
  zero := v.killed_zero hr
  plus := Killed.plus
  kernel m e h _ := h.of_mono ⟨rfl,e.mid⟩ m

include v

end Place
end Coh

end OAI.NumberTheory.BSD.RADCOM
