/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDet
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedPenDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic

/-!
# Recognizing rank laws

Square concavity of rank (and corank of a lexical cut).
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {X : HMat ℕ → C.Cut} {m u : Finset ℕ} {t A B : HMat ℕ}

theorem Ex.sqConcave (hf : F.Ex) (hl : F.IsLocal ℓ) :
    SqConcave F.supp F.dom (fun A => ℓ.obj (F.obj A)) where
  nonneg := hl.rank_nonneg
  midpoint ha hon hd := (hf.rank_affine hl ha hon hd).le

theorem LexCut.sqConcave_corank [C.Reg] (hx : F.LexCut X)
    (hf : F.Ex) (hl : F.IsLocal ℓ) :
    SqConcave F.supp F.dom (fun A => ℓ.obj (F.obj A) - ℓ (X A)) where
  nonneg ha := sub_nonneg.mpr (hl.cut_le hx.toStable ha)
  midpoint ha hon hd := by
    rw [sub_add_sub_comm, mul_sub]
    exact sub_le_sub (hf.rank_affine hl ha hon hd).le
      (hx.rank_convex hf.toLex hl ha hon hd)

variable [C.Linear KB]

namespace IsMixed

variable (hf : F.IsMixed m u t) (hl : F.IsLocal ℓ)
include hf hl

variable [C.Reg] (hx : F.LexCut X)
include hx

variable [Steps]

end IsMixed
end OAI.NumberTheory.BSD.RADCOM.Pen
