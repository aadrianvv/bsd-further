/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Marker basics
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

  {H K : HMat ℕ} {s t : T.A}

namespace WallDom

theorem MarkClosed.nsmul (h : D.MarkClosed P) (hH : P H) (n : ℕ) : P (n • H) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add ih hH

theorem axes_markClosed {s t : Finset ℕ} {rw rw' : Bool}
    (h : (axes t rw').Subdom (axes s rw)) :
    (axes s rw).MarkClosed (axes t rw').Valid :=
  ⟨valid_zero .., fun a => a.add, fun a b => a.add (h.valid b)⟩

theorem markClosed_rat {s t : Finset ℕ} (rw : Bool) (h : t ⊆ s) :
    (axes s rw).MarkClosed (rat t).Valid :=
  axes_markClosed ((rat_sub ..).trans (axes_mono _ h))

end WallDom
namespace WallRep.MarkLaws

variable (h : W.MarkLaws D P m)
include h

theorem swap (hA : D.Valid A) (hH : P H) (hK : P K)
    (hs : s ∈ T.H H) (ht : t ∈ T.H K) :
    m K (A + H) t ⊚ m H A s = m H (A + K) s ⊚ m K A t := by
  rw [← h.mul hA hH hK hs ht, ← h.mul hA hK hH ht hs, add_comm H, mul_comm t]

variable [T.BasicLaws] [C.Linear KB]

end WallRep.MarkLaws
namespace MarkMap

theorem Intertwine.id (t : W.MarkTyped D P m) :
    m.Intertwine D P m (fun A => (W.X A).id) := by
  intro A H s hA hH hs
  have := t.on hA hH hs
  rwₒ [id_comp, comp_id]

theorem Intertwine.trans (h : m.Intertwine D P m' f) (k : m'.Intertwine D P m'' g) :
    m.Intertwine D P m'' (fun A => g A ⊚ f A) := by
  intro A H s hA hH hs
  rw [comp_assoc, h hA hH hs, ← comp_assoc, k hA hH hs, comp_assoc]

theorem Intertwine.symm (h : m.Intertwine D P m' f) (pc : D.MarkClosed P)
    (iso : W.Iso D W' f) (t : W.MarkTyped D P m) (t' : W'.MarkTyped D P m') :
    m'.Intertwine D P m (fun A => (f A).inv) := by
  intro A H s hA hH hs
  have d := t.on hA hH hs
  have d' := t'.on hA hH hs
  have a := iso.on hA
  have b := iso.on (pc.valid hA hH)
  exact WallRep.inv_square (iso.iso hA) (iso.iso (pc.valid hA hH)) (h hA hH hs) (by wt) (by wt)

theorem Agree.symm (h : m.Agree D P m') : m'.Agree D P m :=
  fun _ _ _ a b c => (h a b c).symm

theorem Agree.trans (h : m.Agree D P m') (g : m'.Agree D P m'') : m.Agree D P m'' :=
  fun _ _ _ a b c => (h a b c).trans (g a b c)

theorem Agree.typed (h : m.Agree D P m') (pc : D.MarkClosed P)
    (a : W.Agree D W') (t : W.MarkTyped D P m) :
    W'.MarkTyped D P m' where
  on hA hH hs := by
    rw [← h hA hH hs, ← a.X hA, ← a.X (pc.valid hA hH)]
    exact t.on hA hH hs

end MarkMap
end OAI.NumberTheory.BSD.RADCOM
