/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix

/-! Twin row indexing and interpolation graphs. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

abbrev Twin (m : ℕ) := Bool × Fin m

variable {m : ℕ}

def twinEquiv (m : ℕ) : Twin m ≃ Fin (2*m) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def fstRow (i : Fin m) := twinEquiv m (false, i)

def sndRow (i : Fin m) := twinEquiv m (true, i)

lemma val_fstRow (i : Fin m) : (fstRow i).val = i.val := by
  show i.val + m*0 = _
  simp

lemma val_sndRow (i : Fin m) : (sndRow i).val = m + i.val := by
  show i.val + m*1 = _
  simp [add_comm]

lemma twinCases {P : Fin (2*m) → Prop} (h₁ : ∀ i, P (fstRow i))
    (h₂ : ∀ i, P (sndRow i)) (j : Fin (2*m)) : P j := by
  obtain ⟨⟨b, i⟩, rfl⟩ := (twinEquiv m).surjective j
  cases b
  · exact h₁ i
  · exact h₂ i

lemma sum_twin {A : Type*} [AddCommMonoid A] (f : Fin (2*m) → A) :
    ∑ i, f i = ∑ i, f (fstRow i) + ∑ i, f (sndRow i) := by
  rw [← (twinEquiv m).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

def orient (r : Bool) : Equiv.Perm (Fin m) :=
  if r then Fin.revPerm else Equiv.refl _

def xorFlip (b : Bool) : Equiv.Perm Bool :=
  ⟨Bool.xor b, Bool.xor b, by decide +revert, by decide +revert⟩

def twinOrder (b : Bool) (rev : Bool → Bool) : Fin (2*m) ≃ Twin m :=
  (twinEquiv m).symm.trans ((xorFlip b).prodShear
    (fun a => orient (rev (xorFlip b a))))

lemma twinOrder_first (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (fstRow i) = (b, orient (rev b) i) := by
  rw [fstRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

lemma twinOrder_second (b : Bool) (rev : Bool → Bool) (i : Fin m) :
    twinOrder b rev (sndRow i) = ((!b), orient (rev (!b)) i) := by
  rw [sndRow, twinOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b <;> rfl

def twinNode (t : Bool → ℤ) (a : Twin m) : ℤ := a.2 + t a.1

end OAI.NumberTheory.RankCircuits.Pas
