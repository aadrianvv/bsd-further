/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Ambient.Production
public import OAI.NumberTheory.EllipticRank.FQ.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth

open OAI.NumberTheory.EllipticRank.FQ

/-- FQ input side conditions. -/
structure Runnable (f : Hy Frame) (G : Scale) (A : ℝˢ) : Prop where
  ready : Oracle.Ready
  age : 1 ≤ A ∧ A ≺ ★((f.s.J : ℝ))
  width : Oracle.width ≤ ★((f.s.M : ℝ))
  L_mod : ★(f.s.L) ≼ₐ[G.v] 1
  g_large : 1 ≺ₐ[G.v] ★((f.s.G : ℝ))
  marks_light : G.Light (I := ★(f.Label)) ★(f.labels)
  places_test : Testable ★(f.K.V)

@[internal] def frameOf (p : Hy Production) : Hy Frame := ★(p.frame)

/-- A viewing at one precision. -/
structure Performance where
  p : Hy Production
  G : Scale
  A : ℝˢ
  run : Runnable (frameOf p) G A

abbrev Performance.input (z : Performance) : FQ.Input :=
  { z.run with f := frameOf z.p, G := z.G, A := z.A }

/-- Standardize with `z.p` named `P`. -/
scoped syntax &"pstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| pstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(Lean.mkIdent `P) := ($z).p] $[with $hs*]?)

end OAI.NumberTheory.EllipticRank.Casting
