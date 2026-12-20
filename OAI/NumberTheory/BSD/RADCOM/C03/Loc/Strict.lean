/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineStrict
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Strict shift action

Shift preserves all additive, tag, subobject and quotient operations
strictly. Reduction also strictly preserves tag.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U V : W.C.Cut} {f g : W.C.Arr}

instance : (v.shiftMap t).StrictAdd := (v.isLine t).strictAdd
instance : (v.shiftMap t).StrictTag := (v.isLine t).strictTag
instance : (v.shiftMap t).StrictSub := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictSub
instance : (v.shiftMap t).StrictQuot := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictQuot

theorem shift_plus (A B : W.C.Ob) :
    v.shift t (A ⊞ B) = v.shift t A ⊞ v.shift t B :=
  (v.shiftMap t).ob_plusT A B

theorem shift_sub (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) :=
  (v.shiftMap t).ob_subT u

theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) :=
  (v.shiftMap t).ob_quotT u

theorem shift_tag (A : W.C.Ob) (r) :
    v.shift t (A.tag r) = (v.shift t A).tag r :=
  (v.shiftMap t).ob_tagT A r

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
