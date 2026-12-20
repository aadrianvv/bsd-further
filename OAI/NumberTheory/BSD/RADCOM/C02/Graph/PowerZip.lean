/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Power
public import OAI.NumberTheory.HeckeWeil.G.Recode

/-!
# Recoding the powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Recode

open OAI.NumberTheory.HeckeWeil.G.Frame

variable {F G H : Frame} (r : Recode F G) (A : F)

/-- Canonical gate from power of recoded register to recoded power. -/
def powerZip : (n : ℕ) → powReg (r A) n ⟶ᵍ r (powReg A n)
  | 0 => r.start
  | n + 1 => G.id (r A) ⊠ᵍ powerZip n ≫ᵍ r.zip A (powReg A n)

lemma powerZip_glue (n m k : ℕ) (h : n + m = k) :
    r.powerZip A n ⊠ᵍ r.powerZip A m ≫ᵍ r.zip _ _ ≫ᵍ r.map (powGlue A n m k h) =
      powGlue (r A) n m k h ≫ᵍ r.powerZip A k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [powGlue_zero, powGlue_zero, powerZip]
    chase_gate [powReg]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have e := (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (ih k (by omega)))
    rw [powGlue_succ, powGlue_succ]
    chase_gate [e, powerZip, powReg]

lemma map_powGlue (n m k : ℕ) (h : n + m = k) :
    r.map (powGlue A n m k h) =
      (r.zip _ _)⁻¹ᵍ ≫ᵍ (r.powerZip A n ⊠ᵍ r.powerZip A m)⁻¹ᵍ ≫ᵍ
        powGlue (r A) n m k h ≫ᵍ r.powerZip A k :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (powerZip_glue ..))

end OAI.NumberTheory.HeckeWeil.G.Recode
