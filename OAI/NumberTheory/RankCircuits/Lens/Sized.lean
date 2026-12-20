/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Cell
public import OAI.NumberTheory.RankCircuits.Lens.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace RadialView

variable {X : C.Obj}

/-- Exact length law with multiplicity k on a moderate slot. -/
structure Sized (P : RadialView X) (s : Slot) (k : G.R := 1)
    : Prop extends On P s.a s.b where
  k0 : 0 ≤ k
  klim : k.val ≼ 1
  rank {l r : ℝˢ} (c : s.Cell l r) :
    (P.slice l r).rank = k * G.res (s.muOn l r)

namespace Sized

variable {s : Slot} {P : RadialView X} {k : G.R}

theorem dim (p : P.Sized s k) : X.dim = k * G.res s.mu := by
  have := p.rank s.full
  rw [p.slice_all,s.muOn_full,Hom.rank,
    show (Hom.id X).range = ⊤ by ext; simp [hx_mem]] at this
  exact this

theorem dim_mod {g : Scale} (p : P.Sized s k) (hs : s.Mod g)
    (U : X.Sub) : g.Mod U.dim.val := by
  rtrop [p.dim,p.klim,U.dim_nonneg,U.dim_le]

end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
