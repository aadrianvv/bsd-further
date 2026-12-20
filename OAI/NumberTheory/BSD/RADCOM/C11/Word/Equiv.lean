/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod

/-!
# Equivalences on coordinates or labels of words

On renaming with `e : J ≃ I`, e.g., `renameCoord` sends coordinates forward,
`renameLabel` reads labels backward.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Word

variable {I J K : Type*}

section Rename
variable (e : J ≃ I) (α : Type*)

def renameCoord : J × α ≃ I × α := e.prodCongr (.refl α)

def renameLabel : (I → α) ≃ (J → α) := e.symm.arrowCongr (.refl α)

@[simp] theorem renameLabel_apply (l : I → α) (j : J) :
    renameLabel e α l j = l (e j) := rfl

theorem renameLabel_symm : (renameLabel e α).symm = renameLabel e.symm α := rfl

end Rename

section Unary
variable (α : Type*)

def unaryCoord : α ≃ Unit × α := (Equiv.uniqueProd α Unit).symm

def unaryLabel : (Unit → α) ≃ α := Equiv.funUnique Unit α

theorem unaryLabel_apply (l : Unit → α) : unaryLabel α l = l () := rfl

theorem unaryLabel_symm_apply (x : α) (i) : (unaryLabel α).symm x i = x := rfl

end Unary

section Split
variable (e : J ⊕ K ≃ I) (α : Type*)

def splitCoord : (J × α) ⊕ (K × α) ≃ I × α :=
  (Equiv.sumProdDistrib J K α).symm.trans (renameCoord e α)

def splitLabel : (I → α) ≃ (J → α) × (K → α) :=
  (renameLabel e α).trans (Equiv.sumArrowEquivProdArrow J K α)

theorem splitCoord_inl (p : J × α) :
    splitCoord e α (.inl p) = (e (.inl p.1), p.2) := rfl
theorem splitCoord_inr (p : K × α) :
    splitCoord e α (.inr p) = (e (.inr p.1), p.2) := rfl
@[simp] theorem splitLabel_fst (l : I → α) (j : J) :
    (splitLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem splitLabel_snd (l : I → α) (k : K) :
    (splitLabel e α l).2 k = l (e (.inr k)) := rfl

@[simp] theorem splitLabel_symm_inl (l : (J → α) × (K → α)) (j : J) :
    (splitLabel e α).symm l (e (.inl j)) = l.1 j :=
  congrArg (fun p => p.1 j) ((splitLabel e α).apply_symm_apply l)
@[simp] theorem splitLabel_symm_inr (l : (J → α) × (K → α)) (k : K) :
    (splitLabel e α).symm l (e (.inr k)) = l.2 k :=
  congrArg (fun p => p.2 k) ((splitLabel e α).apply_symm_apply l)

end Split

section Append
variable (e : J ⊕ Unit ≃ I) (α : Type*)

def appendCoord : (J × α) ⊕ α ≃ I × α :=
  (Equiv.sumCongr (.refl _) (unaryCoord α)).trans (splitCoord e α)

def appendLabel : (I → α) ≃ (J → α) × α :=
  (splitLabel e α).trans (Equiv.prodCongr (.refl _) (unaryLabel α))

@[simp] theorem appendLabel_fst (l : I → α) (j : J) :
    (appendLabel e α l).1 j = l (e (.inl j)) := rfl
@[simp] theorem appendLabel_snd (l : I → α) :
    (appendLabel e α l).2 = l (e (.inr ())) := rfl

end Append

section Pair
variable (e : Unit ⊕ Unit ≃ I) (α : Type*)

def pairLabel : (I → α) ≃ α × α :=
  (splitLabel e α).trans (Equiv.prodCongr (unaryLabel α) (unaryLabel α))

@[simp] theorem pairLabel_fst (l : I → α) :
    (pairLabel e α l).1 = l (e (.inl ())) := rfl
@[simp] theorem pairLabel_snd (l : I → α) :
    (pairLabel e α l).2 = l (e (.inr ())) := rfl

end Pair

section Group
variable (e : J × K ≃ I) (α : Type*)

def groupCoord : J × (K × α) ≃ I × α :=
  (Equiv.prodAssoc J K α).symm.trans (renameCoord e α)

def groupLabel : (I → α) ≃ (J → K → α) :=
  (renameLabel e α).trans (Equiv.curry J K α)

@[simp] theorem groupLabel_apply (l : I → α) (j : J) (k : K) :
    groupLabel e α l j k = l (e (j, k)) := rfl

@[simp] theorem groupLabel_symm_apply (l : J → K → α) (i : I) :
    (groupLabel e α).symm l i = l (e.symm i).1 (e.symm i).2 := rfl

end Group

end OAI.NumberTheory.BSD.RADCOM.C11.Word
