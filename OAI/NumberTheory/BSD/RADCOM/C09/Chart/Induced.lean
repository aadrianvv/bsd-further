/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host

/-!
# Induced charts

A criterion via a relation (rather than function) on frames.
We think of `c.Induced e R` as: each `c` frame is realized by some
`e` frame, with matching degree on all cuts. Realization closed
under direct sums.

Then matching degrees applies on the sums so matches graphs of
arrows. All basic axioms descend, boxes if realization closed
under boxes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet} {S T : Shell G}

/-- `c` induced by `e` on realizing frames. -/
structure Induced {V : Type*} (c : Chart S V) (e : Chart T V)
    (R : S.F → T.F → Prop) : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  total {A} : S.Ok A → ∃ A', R A A'
  src {A A'} : R A A' → S.Ok A
  tgt {A A'} : R A A' → T.Ok A'
  eta {A A'} : R A A' → S.η A = T.η A'
  same {A A'} : R A A' → (c.D A).Same (e.D A')
  plus {A A' B B'} : R A A' → R B B' → R (S.plus A B) (T.plus A' B')

namespace Induced

variable {R : S.F → T.F → Prop} {A B : S.F} {A' B' : T.F} {X : G.Cut}

section
variable {V : Type*} {c : Chart S V} {e : Chart T V} (h : c.Induced e R)
include h

theorem reg (ha : R A A') : c.Reg A X ↔ e.Reg A' X := (h.same ha).iff _

theorem deg (ha : R A A') (hx : c.Reg A X) : c.deg A X = e.deg A' X :=
  (h.same ha).eq hx

theorem deg' (ha : R A A') (hx : e.Reg A' X) : c.deg A X = e.deg A' X :=
  h.deg ha ((h.reg ha).mpr hx)

end

variable {c : Chart S ℝ} {e : Chart T ℝ} {f : G.Arr}

section
variable (h : c.Induced e R)
include h

theorem rational (ha : R A A') (hb : R B B') :
    c.Rational A B f ↔ e.Rational A' B' f :=
  ⟨fun hf => ⟨h.tgt ha, h.tgt hb, by rw [← h.eta ha, ← h.eta hb]; exact hf.on,
    (h.reg (h.plus ha hb)).mp hf.reg⟩,
    fun hf => ⟨h.src ha, h.src hb, by rw [h.eta ha, h.eta hb]; exact hf.on,
      (h.reg (h.plus ha hb)).mpr hf.reg⟩⟩

variable (he : e.Law)
include he

theorem d (ha : R A A') : c.d A = e.d A' := by
  rw [Chart.d,Chart.d,h.eta ha,h.deg' ha (he.full (h.tgt ha))]

theorem pole (ha : R A A') (hb : R B B') (hf : c.Rational A B f) :
    c.pole A B f = e.pole A' B' f := by
  rw [Chart.pole,Chart.pole,h.d he ha,h.deg (h.plus ha hb) hf.reg]

theorem integral (ha : R A A') (hb : R B B') :
    c.Integral A B f ↔ e.Integral A' B' f :=
  ⟨fun hf => ⟨(h.rational ha hb).mp hf.toRational,
    (h.pole he ha hb hf.toRational).symm.trans hf.pole_eq⟩,
    fun hf => let r := (h.rational ha hb).mpr hf.toRational
      ⟨r,(h.pole he ha hb r).trans hf.pole_eq⟩⟩

theorem tight (ha : R A A') (hb : R B B') :
    c.Tight A B f ↔ e.Tight A' B' f := by
  constructor
  · intro hf
    have hi := (h.integral he ha hb).mp hf.toIntegral
    refine ⟨hi, ?_⟩
    rw [← h.deg' ha (hi.ker he),← h.deg' hb (hi.im he),hf.deg_ker_im,h.d he ha]
  · intro hf
    refine ⟨(h.integral he ha hb).mpr hf.toIntegral, ?_⟩
    rw [h.deg' ha (hf.ker he),h.deg' hb (hf.im he),hf.deg_ker_im,h.d he ha]

end

section
variable [G.Length] [G.Tensor] [G.Rectangle]
  {Sm Sn Tm Tn : Shell G} {cm : Chart Sm ℝ} {cn : Chart Sn ℝ}
  {em : Chart Tm ℝ} {en : Chart Tn ℝ}
  {Rm : Sm.F → Tm.F → Prop} {Rn : Sn.F → Tn.F → Prop}
  {P : Sm.Box Sn S} {Q : Tm.Box Tn T}
  (h : c.Induced e R) (he : e.Law)
  (hm : cm.Induced em Rm) (hn : cn.Induced en Rn)
  (box : ∀ {A A' B B'}, Rm A A' → Rn B B' → R (P.box A B) (Q.box A' B'))
  (hb : em.Boxed en e Q)
include h he hm hn box hb

end
end Induced
end OAI.NumberTheory.BSD.RADCOM.Chart
