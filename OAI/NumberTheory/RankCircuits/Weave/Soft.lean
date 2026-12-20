/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Chart
public import OAI.NumberTheory.RankCircuits.Lens.Eye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

/-- Integrated flag leakage through a scale (unit length 1). -/
@[trop_unfold] def SoftVia (g : Scale) (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  g.Tiny (X.leak f Y).val

namespace SoftVia

variable {g : Scale} {X X' : V.Flag} {Y Y' : W.Flag} {f : V ⟶ₕ W}

theorem of_via (h : X.Via f Y) : X.SoftVia g f Y := by rtrop [h.leak]

attribute [local trop_trigger leak] leak_nonneg

theorem sup (h : X.SoftVia g f Y) (k : X'.SoftVia g f Y') :
    (X ⊔ X').SoftVia g f (Y ⊔ Y') := by rtrop [leak_sort f X X' Y Y']

theorem shift (h : X.SoftVia g f Y) (a ma) :
    (X.shift a ma).SoftVia g f (Y.shift a ma) := by simpa [SoftVia] using h

theorem id_iff : X.SoftVia g (Hom.id V) X' ↔ g.Tiny (X.over X').val := by
  rw [SoftVia,leak_id]

theorem tiny_d₁ (h : X.SoftVia g (Hom.id V) X') (k : X'.SoftVia g (Hom.id V) X) :
    g.Tiny (X.d₁ X').val := by
  rw [id_iff] at *
  unfold d₁
  rtrop

theorem of_cut (x : X.Fits g) (y : Y.Fits g)
    (h : ∀ t, f.image (X.cut t) ⊆ₐ[g] Y.cut t) :
    X.SoftVia g f Y := by
  rcases le_total g G with e|e
  · suffices X.leak f Y =ₐ[G.res g.v] 0 by rtrop
    obtain ⟨b,b0,bm,xb,yb⟩ := x.both y
    layer t
    rcases le_total t (-b) with l|l
    · left; rw [yb.1 l]; simp
    rcases lt_or_ge b t with u|u
    · left; rw [xb.2 u]; simp
    right
    rtrop [(h t).tiny]
  · apply of_via
    intro t
    apply Sub.leak_eq_zero.mp
    rtrop [(h t).tiny]

end SoftVia
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
