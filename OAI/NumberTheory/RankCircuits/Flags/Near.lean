/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Iso

/-! Approximate identities in an Arena. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt
open NSA

variable {G : Scale} {A : Arena G} {V : A.Obj}

/-- Near through a scale. -/
@[trop_unfold] def Near (g : Scale) (X Y : V.Pt) : Prop := g.Tiny (X.d Y).val

namespace Near

variable {g : Scale} {X Y Z W : V.Pt}

@[refl] theorem refl (X : V.Pt) : X.Near g X := by
  unfold Near; rw [d_self]; rtrop

@[symm] theorem symm (h : X.Near g Y) : Y.Near g X := by
  unfold Near; rw [d_comm]; exact h

theorem trans (h : X.Near g Y) (k : Y.Near g Z) : X.Near g Z := by
  rtrop [d_triangle X Y Z]

instance : Trans (Near (V:=V) g) (Near g) (Near g) := ⟨trans⟩

theorem weaken (h : X.Near g Y) {k} (w : k ≤ g) : X.Near k Y := by rtrop

theorem add (h : X.Near g Y) (k : Z.Near g W) : (X+Z).Near g (Y+W) := by
  rtrop [d_add X Y Z W]

theorem iso (h : X.Near g Y) {B : Arena G} {U : B.Obj} (i : V.Iso U) :
    (i X).Near g (i Y) := by unfold Near; rw [i.d]; exact h

theorem d (h : X.Near g Y) (k : Z.Near g W) :
    g.Tiny ((X.d Z - Y.d W).val) := by
  rtrop [abs_d_sub_pair X Y Z W]

theorem norm (h : X.Near g Y) :
    g.Tiny ((X.norm - Y.norm).val) := h.d (refl _)

theorem norm_mod (h : X.Near g Y) (m : g.Mod X.norm.val) :
    g.Mod Y.norm.val := by rtrop [h.norm]

theorem norm_sq (h : X.Near g Y) (m : g.Mod X.norm.val) :
    g.Tiny ((X.norm^2 - Y.norm^2).val) := by
  rw [sq_sub_sq]
  rtrop [h.norm]

theorem d_sq (h : X.Near g Y) (k : Z.Near g W) (m : g.Mod (X.d Z).val) :
    g.Tiny ((X.d Z ^ 2 - Y.d W ^ 2).val) := by
  rw [sq_sub_sq]
  rtrop [h.d k]

theorem pair_one (h : X.Near g Y) (n : g.Mod Z.norm.val) :
    g.Tiny ((X.pair Z - Y.pair Z).val) := by
  rtrop [abs_pair_sub X Y Z]

theorem pair (h : X.Near g Y) (k : Z.Near g W)
    (m : g.Mod X.norm.val) (n : g.Mod Z.norm.val) :
    g.Tiny ((X.pair Z - Y.pair W).val) := by
  rtrop [h.pair_one n,k.pair_one (h.norm_mod m),pair_comm Y Z,pair_comm Y W]

theorem d₁ (h : X.Near g Y) (m : g.Mod V.mass.val) :
    g.Tiny (X.d₁ Y).val := by rtrop [d₁_le_d X Y]

theorem tail (h : X.Near g Y) (k : Z.Near g W) (a : G.R) :
    g.Tiny ((X.tail Z a - Y.tail W a).val) := by
  rtrop [abs_tail_sub X Z Y W a]

end Near
end OAI.NumberTheory.RankCircuits.Arena.Pt
