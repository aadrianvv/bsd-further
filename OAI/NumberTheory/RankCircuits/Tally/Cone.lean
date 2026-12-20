/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tally.ConePair

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth

variable {K : Type*} [Field K] [LinearOrder K]

@[trop_unfold] def PlusBound (k x y : K) : Prop := x ≼ₐ[k] y ∧ 0 ≤ y
scoped notation:50 x:51 " ≼₊ " y:51 => PlusBound 2 x y
scoped notation:50 x:51 " ≼₊[" k "] " y:51 => PlusBound k x y

@[trop_unfold] def TotLittle (k x y : K) : Prop := (x = 0 ∨ x ≺ₐ[k] y) ∧ 0 ≤ y


variable [IsStrictOrderedRing K]

theorem PlusBound.cone (k : K) : ConeRel (PlusBound k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

theorem TotLittle.cone (k : K) : ConeRel (TotLittle k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

variable {I : Obj} {μ : HMeasure I} [HMeasure.SlimSupport μ] {s} [Support μ s]

instance (k) : Ascend (heval μ) (PlusBound k) := (PlusBound.cone k).ascendH
instance (k) : Ascend (heval μ) (TotLittle k) := (TotLittle.cone k).ascendH

variable {G : Scale} [G.ModMass μ]

instance (k) : Ascend (reval (G:=G) μ) (PlusBound k) := (PlusBound.cone k).ascendR
instance (k) : Ascend (reval (G:=G) μ) (TotLittle k) := (TotLittle.cone k).ascendR

end OAI.NumberTheory.RankCircuits.Tally

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth

end OAI.NumberTheory.RankCircuits.Tally
