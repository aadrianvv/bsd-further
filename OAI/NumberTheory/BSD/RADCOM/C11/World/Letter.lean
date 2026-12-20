/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Repart
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws

/-!
# Rebase and letter calculus

`A.rebase` (column), `c.rebase` (column chart) change the base along an
object equality. Often the equality is between a word of length one
and a literal letter. We use this to transfer properties of words to
letters.

* `Words.Law.unique`: identifying length-one words.
* `Words.Law.boxed_append`, etc.: box laws for splits involving
  letters.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} {W X Y Z : C.Ob}

namespace Sheet.Ob.Col

theorem oneCol_rebase (h : X = Y) : X.oneCol.rebase h = Y.oneCol := by
  subst Y; rfl

theorem repart_eq_rebase (A : X.Col) (h : X = Y) {f : C.Arr}
    (e : f = Y.id) {hf : f :ₒ Y ⟶ X} {fi : f.Iso} :
    A.repart hf fi = A.rebase h := by
  subst X f; exact A.repart_id

theorem asWord_oneCol [C.Tensor] (W : C.Ob) :
    W.oneCol.asWord = (W.word Unit).oneCol :=
  oneCol_rebase _

end Sheet.Ob.Col

namespace Chart

section
variable {V : Type*} (c : Chart X.columnShell V)

theorem row_rebase (h : X = Y) :
    (c.rebase h).row = c.row := by subst Y; rfl

theorem row_unword [C.Tensor] (d : Chart (X.word Unit).columnShell V) :
    d.unword.row = d.row :=
  d.row_rebase _

end

variable {c : Chart X.columnShell ℝ}

theorem Law.rebase (h : c.Law) (e : X = Y) :
    (c.rebase e).Law := by subst Y; exact h

theorem Columns.rebase (h : c.Columns) (e : X = Y) :
    (c.rebase e).Columns := by subst Y; exact h

theorem Scalars.rebase {K : Type*} [Field K] [C.Linear K] (h : c.Scalars K) (e : X = Y) :
    (c.rebase e).Scalars K := by subst Y; exact h

theorem rebase_integral_iff (e : X = Y) (f : C.Arr) :
    (c.rebase e).Integral Y.oneCol Y.oneCol f ↔ c.Integral X.oneCol X.oneCol f := by
  subst Y; rfl

variable [C.Tensor] [C.Length] [C.Rectangle]

theorem Boxed.rebase {d : Chart Y.columnShell ℝ} {b : Chart Z.columnShell ℝ}
    {f : C.Arr} {hf : f :ₒ Z ⟶ X * Y} {fi : f.Iso}
    (h : c.Boxed d b (columnBox hf fi))
    {X' Y' Z'} (hx : X = X') (hy : Y = Y') (hz : Z = Z') :
    (c.rebase hx).Boxed (d.rebase hy) (b.rebase hz)
      (columnBox (by simpa only [← hx, ← hy, ← hz] using hf) fi) := by
  subst X' Y' Z'; exact h

theorem Cyl.rebase {d : Chart Y.columnShell ℝ} {b : Chart Z.columnShell ℝ}
    {f : C.Arr} {hf : f :ₒ Z ⟶ X * Y} {fi : f.Iso}
    (h : c.Cyl d b (columnBox hf fi))
    {X' Y' Z'} (hx : X = X') (hy : Y = Y') (hz : Z = Z') :
    (c.rebase hx).Cyl (d.rebase hy) (b.rebase hz)
      (columnBox (by simpa only [← hx, ← hy, ← hz] using hf) fi) := by
  subst X' Y' Z'; exact h

end Chart

variable [C.Tensor]
variable {I J : Type} [Fintype I] [Fintype J]

namespace Sheet.Ob
variable (W : C.Ob)

theorem word_unique (I : Type) [Fintype I] [Subsingleton I] [Nonempty I] :
    W.word I = W :=
  Finset.ten_univ_unique _ (Classical.arbitrary I)

theorem wordRename_unique [Subsingleton I] (e : J ≃ I) :
    W.wordRename e = (W.word I).id :=
  reTen_of_apart _ _ (fun _ _ h => (h (Subsingleton.elim ..)).elim)

theorem wordPrepend_on (e : Unit ⊕ J ≃ I) :
    W.wordSplit e :ₒ W.word I ⟶ W * W.word J := by
  simpa only [word_unary] using W.wordSplit_on e

def wordPrependBox (e : Unit ⊕ J ≃ I) :
    W.columnShell.Box (W.word J).columnShell (W.word I).columnShell :=
  columnBox (W.wordPrepend_on e) (W.wordSplit_iso e)

end Sheet.Ob

namespace C11.Words

variable {U : Type} {w : Words W U}

theorem letter_row (w : Words W U) (u : U) :
    (w.letter u).row = (w.chart (fun _ : Unit => u)).row :=
  Chart.row_unword _

theorem ZeroTotal.letter (h : w.ZeroTotal) (u : U) (A : W.Col) :
    (w.letter u).d A = 0 :=
  h (fun _ => u) A.asWord

theorem Nonpos.letter (h : w.Nonpos) (u : U) {A : W.Col} {x}
    (hx : (w.letter u).Reg A x) :
    (w.letter u).deg A x ≤ 0 :=
  h (A := A.asWord) (fun _ => u) hx

theorem Scalars.letter {K : Type*} [Field K] [C.Linear K] (h : w.Scalars K)
    (u : U) : (w.letter u).Scalars K :=
  (h (fun _ => u)).rebase W.word_unary

variable [C.Length] [C.Rectangle]
variable [DecidableEq I] [Nonempty I] [DecidableEq J] [Nonempty J]

theorem Law.law_letter (h : w.Law) (u : U) : (w.letter u).Law :=
  (h.law _).rebase W.word_unary

theorem Law.columns_letter (h : w.Law) (u : U) : (w.letter u).Columns :=
  (h.columns _).rebase W.word_unary

theorem Spectator.zero_letter [Zero U] (h : w.Spectator) {A : W.Col} {x}
    (hx : (w.letter 0).Reg A x) :
    (w.letter 0).deg A x = 0 :=
  h.zero (A := A.asWord) hx


theorem Law.unique [Subsingleton I] (h : w.Law) (p : I → U) (i : I) :
    (w.chart p).Same ((w.letter (p i)).rebase (W.word_unique I).symm) := by
  let e : Unit ≃ I := ⟨fun _ => i, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim ..⟩
  let t : W.word I = W.word Unit := (W.word_unique I).trans W.word_unary.symm
  intro A
  have := h.rename e p (A.rebase t)
  have ea : (A.rebase t).rename e = A :=
    Ob.Col.repart_eq_rebase _ t.symm (W.wordRename_unique e)
  rw [ea] at this
  exact this

theorem Law.boxed_append (h : w.Law) (e : J ⊕ Unit ≃ I) (p : I → U) :
    (w.chart (p ∘ e ∘ Sum.inl)).Boxed (w.letter (p (e (.inr ()))))
      (w.chart p) (W.wordAppendBox e) :=
  (h.boxed e p).rebase rfl W.word_unary rfl

theorem Spectator.cyl_prepend [Zero U] (h : w.Spectator) (e : Unit ⊕ J ≃ I) (p : I → U)
    (hz : p ∘ e ∘ Sum.inr = 0) :
    (w.letter (p (e (.inl ())))).Cyl (w.chart (I := J) 0)
      (w.chart p) (W.wordPrependBox e) :=
  Chart.Cyl.rebase (h.cyl e p hz) W.word_unary rfl rfl

end C11.Words
end OAI.NumberTheory.BSD.RADCOM
