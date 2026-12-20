/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Window
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.PanelDefs

/-!
# Transport of places along morphisms

`F.Places v w` means preservation of the lines, `F.SpecPlaces v w`
adds `Extended` for both and preservation of specialization.

For `p : F.Places v w`, lemmas such as `p.shift`, `p.red`,
`p.reduce` can be used to push `F` through the corresponding operation
at the place. Also `p.coprime`, `p.bound`, `p.spec_reg`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet Arr Ob

variable {W V Z : Coh} [W.Strict] [V.Strict] [Z.Strict]
variable {v : W.Place} {w : V.Place} {z : Z.Place}
variable {F : W.Map V} {G : V.Map Z} {A B : W.C.Ob} {X : W.G.Cut}

@[wt] theorem line (F : W.Map V) (a : W.Line A) : V.Line (F.c.ob A) :=
  ⟨F.bundle a.bundle, by rw [F.eta_ob, a.eta, F.g.ob_one]⟩

/-- Basic place on the target with transported lines. -/
@[expose] noncomputable def pushPlace (F : W.Map V) (v : W.Place) : V.Place :=
  .basic v.weight (fun t => F.c.ob (v.line t)) v.pos
    (by rw [v.zero, F.c.ob_one])
    (by intros; rw [v.add, F.c.ob_mulT])
    (fun t => F.line (v.isLine t))
    (fun p => F.below (v.mono p))
    (fun t => (F.d (v.line t)).trans (v.d_line t))

theorem places_pushPlace (F : W.Map V) (v) : F.Places v (F.pushPlace v) :=
  ⟨fun _ => rfl⟩

theorem places_id (v : W.Place) : (id W).Places v v := ⟨fun _ => rfl⟩

namespace Places

theorem comp (q : G.Places w z) (p : F.Places v w) :
    (G.comp F).Places v z where
  line t := by rw [comp_c_ob, p.line, q.line]

variable (p : F.Places v w)
include p

theorem weight : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem shift (t A) : F.c.ob (v.shift t A) = w.shift t (F.c.ob A) := by
  rw [Place.shift, F.c.ob_mulT, p.line, Place.shift]

theorem shiftArr (t f) : F.c.arr (v.shiftArr t f) = w.shiftArr t (F.c.arr f) := by
  rw [Place.shiftArr, F.c.arr_mulT, F.c.arr_idT, p.line, Place.shiftArr]

theorem shiftCut (t U) : F.c.cut (v.shiftCut t U) = w.shiftCut t (F.c.cut U) := by
  rw [Place.shiftCut, F.c.cut_mul, F.c.cut_fullT, p.line, Place.shiftCut]

theorem step (s t A) : F.c.arr (v.step s t A) = w.step s t (F.c.ob A) := by
  rcases le_or_gt s t with e|e
  · unfold Place.step
    rw [F.c.arr_mulT, F.arr_incl (v.mono e), p.line, p.line, F.c.arr_idT]
  · rw [v.step_eq_zero_of_lt e, w.step_eq_zero_of_lt e,
        F.c.arr_zeroT, p.shift, p.shift]

theorem incoming (h A) : F.c.arr (v.incoming h A) = w.incoming h (F.c.ob A) := by
  rw [v.incoming_eq, p.step, w.incoming_eq]

theorem power (h A) : F.c.cut (v.power h A) = w.power h (F.c.ob A) := by
  unfold Place.power
  rw [F.c.cut_imT, p.incoming]

theorem red (h A) : F.c.ob (v.red h A) = w.red h (F.c.ob A) := by
  rwₒ [v.red_eq_quot, F.c.ob_quotT, p.power, w.red_eq_quot]

theorem reduce (h A) : F.c.arr (v.reduce h A) = w.reduce h (F.c.ob A) := by
  rwₒ [v.reduce_eq_proj, F.c.arr_projT, p.power, w.reduce_eq_proj]

theorem tape (h) : F.c.ob (v.tape h) = w.tape h := by
  rw [← v.red_one, p.red, F.c.ob_one, w.red_one]

theorem redArr (h f) : F.c.arr (v.redArr h f) = w.redArr h (F.c.arr f) := by
  unfold Place.redArr
  rw [F.c.arr_mulT, F.c.arr_idT, p.tape]

theorem killed_iff {h} : w.Killed h (F.c.ob A) ↔ v.Killed h A := by
  have e : w.power h (F.c.ob A) = ⊥ ↔ v.power h A = ⊥ := by
    rw [← F.c.cut_injT (v.power_le h A) bot_le, F.c.cut_bot, p.power]
  exact ⟨fun a => ⟨a.nonneg, e.mp a.power⟩, fun a => ⟨a.nonneg, e.mpr a.power⟩⟩

theorem killed {h} (a : v.Killed h A) : w.Killed h (F.c.ob A) :=
  p.killed_iff.mpr a

theorem local_iff : w.Local (F.c.ob A) ↔ v.Local A :=
  exists_congr fun _ => p.killed_iff

theorem coprime_iff {v' w'} (p' : F.Places v' w') :
    w.Coprime w' ↔ v.Coprime v' := by
  apply forall_congr' fun h => forall_congr' fun k => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← F.c.cut_injT (sup_le (v.power_le h _) (v'.power_le k 1)) le_rfl,
      F.c.cut_sup, p.power, p'.power, F.c.cut_fullT, F.c.ob_one]

theorem coprime {v' w'} (p' : F.Places v' w') (h : v.Coprime v') :
    w.Coprime w' :=
  (p.coprime_iff p').mpr h

theorem spec_reg {h} (e : 0 ≤ h) (x : W.Reg A X) :
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X) := by
  rw [v.spec_reg e x, w.spec_reg e (F.reg x),
    ← Place.tape, ← Place.tape, F.c.cut_mul, F.c.cut_fullT, p.tape, F.cut_sat x]

theorem winProj (l u A) :
    F.c.arr (v.winProj l u A) = w.winProj l u (F.c.ob A) := by
  unfold Place.winProj
  rw [p.shiftArr, p.reduce]

theorem winSpec_reg {l u} (e : l ≤ u) (x : W.Reg A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec_reg (sub_nonneg.mpr e) x]

theorem bound {l u} (b : v.Bound l u A B) :
    w.Bound l u (F.c.ob A) (F.c.ob B) where
  le := b.le
  bundle := F.bundle b.bundle
  lo := p.shift l A ▸ F.below b.lo
  hi := p.shift u A ▸ F.below b.hi

theorem latticeOf {l u U} (e : U ≤ (v.win l u A).full) :
    F.c.ob (v.latticeOf l u A U) = w.latticeOf l u (F.c.ob A) (F.c.cut U) := by
  unfold Place.latticeOf
  rwₒ [F.c.ob_subT, F.c.cut_comapT, p.shift, p.winProj]

theorem val (A B) :
    w.val (F.c.ob A) (F.c.ob B) = v.val A B := by
  unfold Place.val
  rw [F.d, F.d, p.weight]

end Places

namespace SpecPlaces

variable (p : F.SpecPlaces v w)
include p

end SpecPlaces
end OAI.NumberTheory.BSD.RADCOM.Coh.Map
