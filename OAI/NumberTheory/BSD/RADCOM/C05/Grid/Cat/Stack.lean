/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.BlockDiag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Stacks of grids

`Stacked`: W decomposes pointwise into parts Z, with block diagonal edges.
Use `stack_stacked s h` for `Grid.stack`. Then access theorems
`.typed`, `.block`, `.inc`, `.pr`, `.mat`, `.diag`, ...
Also covers e.g. tensoring a grid with a coefficient stack.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

namespace Grid

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {Z : ι → Grid T C} {S : Face → HMat ℕ → C.Stack ι}

/-- Pointwise stack decomposition. Part and total equalities required everywhere,
commuting squares required only in-domain. -/
structure Stacked (W : Grid T C) (D : GridDom) (Z : ι → Grid T C)
    (S : Face → HMat ℕ → C.Stack ι) : Prop where
  part (F : Face) (A : HMat ℕ) (i) : (S F A).part i = (Z i).X F A
  total (F : Face) (A : HMat ℕ) : (S F A).total = W.X F A
  block {e : Edge T} : D.Active e →
    (S e.srcF e.srcA).BlockDiag (S e.tgtF e.tgtA) (fun i => (Z i).arrow e) (W.arrow e)

theorem stackAt_part (s : C.StackShape ι) (Z : ι → Grid T C) (F A i) :
    (stackAt s Z F A).part i = (Z i).X F A := rfl

theorem stack_stacked (s : C.StackShape ι) (h : ∀ i, (Z i).Typed D) :
    (stack s Z).Stacked D Z (stackAt s Z) where
  part _ _ _ := rfl
  total _ _ := rfl
  block he := by
    refine ⟨fun i => h i he, ?_⟩
    simp only [stack_arrow, Sheet.StackShape.block,
      fun i => (h i he).src, fun i => (h i he).tgt]
    rfl

theorem stack_shift (s : C.StackShape ι) (Z : ι → Grid T C) (A) :
    (stack s Z).shift A = stack s (fun i => (Z i).shift A) := rfl

namespace Stacked

variable (h : W.Stacked D Z S)
include h

theorem typed : W.Typed D := by
  intro e he
  rw [← h.total, ← h.total]
  exact (h.block he).on

theorem d (n : D.Node F) (a : D.Valid A) (s : D.Step p) :
    (S F A).BlockDiag (S F (A + p.wt)) (fun i => (Z i).d F p A) (W.d F p A) :=
  h.block (.wall n a s)

theorem res (n : D.Node F) (m : D.Node G) (r : G.Refines F) (a : D.Valid A) :
    (S F A).BlockDiag (S G A) (fun i => (Z i).res F G A) (W.res F G A) :=
  h.block (.res n m r a)

theorem inc (i) : (Z i).Hom D W (fun F A => (S F A).inc i) where
  on _ _ := by rw [← h.part, ← h.total]; wt
  comm he := ((h.block he).inc i).symm

theorem pr (i) : W.Hom D (Z i) (fun F A => (S F A).pr i) where
  on _ _ := by rw [← h.part, ← h.total]; wt
  comm he := (h.block he).pr i

theorem mat {Z' : κ → Grid T C} {S'} (h' : V.Stacked D Z' S')
    {φ : κ → ι → Face → HMat ℕ → C.Arr}
    (k : ∀ j i, (Z i).Hom D (Z' j) (φ j i)) :
    W.Hom D V (fun F A => (S F A).mat (S' F A) (fun j i => φ j i F A)) where
  on _ _ := by rw [← h.total, ← h'.total]; wt
  comm he := by
    rw [(h.block he).diag, (h'.block he).diag,
      Stack.mat_diag _ _ _ _ (h.block he).part, Stack.diag_mat _ _ _ (h'.block he).part]
    exact congrArg _ (funext fun j => funext fun i => (k j i).comm he)

variable {u : ι → Face → HMat ℕ → C.Arr}

theorem desc (v : V.Typed D) (k : ∀ i, (Z i).Hom D V (u i)) :
    W.Hom D V (fun F A => (S F A).desc (V.X F A) (fun i => u i F A)) where
  on _ _ := by rw [← h.total]; wt
  comm he := by
    rw [(h.block he).diag, Stack.desc_diag _ _ _ _ (h.block he).part, Stack.comp_desc _ (v he)]
    exact congrArg _ (funext fun i => (k i).comm he)

variable {Z' : ι → Grid T C} {S' : Face → HMat ℕ → C.Stack ι}

theorem diag (h' : V.Stacked D Z' S') (k : ∀ i, (Z i).Hom D (Z' i) (u i)) :
    W.Hom D V (fun F A => (S F A).diag (S' F A) (fun i => u i F A)) where
  on _ _ := by rw [← h.total, ← h'.total]; wt
  comm he := by
    rw [(h.block he).diag, (h'.block he).diag,
      Stack.diag_comp_diag _ _ _ (h.block he).part, Stack.diag_comp_diag]
    · exact congrArg _ (funext fun i => (k i).comm he)
    · intro i
      rw [h.part, h'.part]
      exact (k i).src he

theorem cuts (d : D.Closed) (hz : ∀ i, (Z i).Cuts D) : W.Cuts D := by
  intro F A p n m a hp hi
  have hd := h.d n (d.wall.back a hp) hp
  rw [sub_add_cancel] at hd
  exact ⟨hd.mono fun i => (hz i n m a hp hi).1,
    hd.exact (h.res n m (Face.refines_insert ..) a) fun i => (hz i n m a hp hi).2⟩

end Stacked

theorem Typed.stack (s : C.StackShape ι) (h : ∀ i, (Z i).Typed D) : (stack s Z).Typed D :=
  (stack_stacked s h).typed

/-! ## Stacks under tensor -/

variable [C.Tensor]

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
