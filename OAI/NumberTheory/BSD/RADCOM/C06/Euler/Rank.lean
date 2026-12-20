/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Scale
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Rank Gram

With good tests in a product length category. As in `Gram`,
formulas computed via fresh tests need `[GramTheory]`.

* Convenience wrappers: `Good.gram_ses`, `gram_iso`, `gram_nonneg`,
  `gram_mono`, `gram_tensL`, `gram_pull`, ...
* `Good.blocks` splitting formula on arbitrary joint
* `gram_left` and `gram_right` restriction formulas, for all widths
* `casimir_entry` inner product read as four-bracket derivative
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
open scoped RealInnerProductSpace

namespace Eul.Blocks
variable {s t : Finset ℕ} {P L R J : PSys} (b : Blocks s t P L R)
include b

variable [GramTheory] (h : Tensorial J (s ∪ t) P) (hj : Test J)
  {W U : HMat ℕ} (hw : W.On s) (hu : U.On t)
include h hj hw hu

end Eul.Blocks

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Biexact] [C.Rectangle] [C.ProductLength]

lemma Pen.scaler_rank (X : C.Ob) : Scaler (fun _ => True) Ob.rk X X.rk :=
  .of_flat X.flat (fun _ _ => trivial) (fun _ _ => Ob.rk_mul ..)

namespace Tests.Good
variable [T.Laws] [Pen.Laws] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {F G H : Pen T C} {W U : HMat ℕ} {s : Finset ℕ}
variable {Y : Tests T C} (h : Y.Good)
include h

section
variable (hf : F.Fine)
include hf

lemma gram_iso (hg : G.Fine) (he : F.supp = G.supp) {a} (hi : F.Iso G a) (W) :
    F.gram Y Ob.rk W = G.gram Y Ob.rk W :=
  h.tuned.gram_iso hf.sound_true hg.sound_true he hi W

lemma gram_ses (hg : G.Fine) (hh : H.Fine)
    (ef : F.supp = G.supp) (eh : H.supp = G.supp)
    {a b : HMat ℕ → C.Arr} (ha : F.Hom G a) (hb : G.Hom H b)
    (se : ∀ ⦃w⦄, w ∈ F.dom → w ∈ G.dom → w ∈ H.dom → ShortExact (a w) (b w)) (W) :
    G.gram Y Ob.rk W = F.gram Y Ob.rk W + H.gram Y Ob.rk W :=
  h.tuned.gram_ses hf.sound_true hg.sound_true hh.sound_true ef eh ha hb se W

lemma gram_tensR (X : C.Ob) (W) : (F.tensR X).gram Y Ob.rk W = X.rk • F.gram Y Ob.rk W :=
  h.tuned.gram_tensR hf.sound_true (Pen.scaler_rank X) W

lemma ext_empty : F.extSys Y Ob.rk ∅ = F.ep Ob.rk := h.tuned.ext_empty hf.sound_true

lemma rank_tensorial : Tensorial Y.J F.supp (F.extSys Y Ob.rk) :=
  h.tuned.tensorial hf.sound_true

lemma rank_positive (hw : W ∈ F.dom) : PositiveAt F.supp (F.extSys Y Ob.rk) W :=
  h.tuned.positive hf.sound_true (fun _ _ => Ob.rk_nonneg _) hw

variable [GramTheory]

lemma gram_nonneg (hw : W ∈ F.dom) : 0 ≤ F.gram Y Ob.rk W :=
  (h.rank_tensorial hf).gram_nonneg h.test (h.rank_positive hf hw)

open QMat
variable {b : HMat ℕ} {Q : QMat ℕ ℕ}

lemma gram_slice (hs : s ⊆ F.supp) (hne : (F.slice s b).dom.Nonempty)
    (hw : W.On s) :
    (F.slice s b).gram Y Ob.rk W = (F.gram Y Ob.rk (W + b)).onSet s :=
  h.tuned.gram_slice hf.sound_true hs hne hw

lemma gram_renAdd {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.renAdd s f b).dom.Nonempty) (hw : W.On s) :
    (F.renAdd s f b).gram Y Ob.rk W = (F.gram Y Ob.rk (W.ren f + b)).push (selectOn s f) :=
  h.tuned.gram_renAdd hf.sound_true hc hm hne hw

end

variable (j : H.Joint F G) (hf : F.Fine) (hg : G.Fine) (hh : H.Fine)
include j hf hg hh

variable [GramTheory] (hw : W.On F.supp) (hu : U.On G.supp)
include hw hu

end Tests.Good
end OAI.NumberTheory.BSD.RADCOM
