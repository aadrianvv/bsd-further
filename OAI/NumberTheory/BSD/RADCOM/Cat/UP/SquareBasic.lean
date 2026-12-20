/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Square
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub

/-!
# Square operations

Horizontal maps are assumed total.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Map.UPLink

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

theorem reflect_arr [T.Total] [T.Faithful] {l m : F.UPLink} {f g}
    (hs : ∀ᶠ i in U, f i :ₒ l.src i ⟶ m.src i) (ht : g :ₒ l.tgt ⟶ m.tgt)
    (h : (q.send l).Arr (q.send m) (fun i => (S i).arr (f (φ i))) (T.arr g)) :
    l.Arr m f g :=
  ⟨hs, Map.Faithful.inj (by wt) (by wt) (by wt)
    ((q.arr (show l.Arr m f _ from ⟨hs, rfl⟩)).unique h)⟩

section
variable [∀ i, (S i).StrictAdd] [T.StrictAdd]

@[simp] theorem send_zero : q.send 0 = 0 :=
  eq_zero (funext fun i => (S i).ob_zero) T.ob_zero

@[simp] theorem send_plus [∀ i, (S i).Total] [T.Total] (l m : F.UPLink) :
    q.send (l.plus m) = (q.send l).plus (q.send m) := by
  refine eq_plus (funext fun i => (S i).ob_plusT ..) ?_ ?_
  · simpa only [Map.arr_fstT] using! q.arr (Map.UPLink.Arr.fst l m)
  · simpa only [Map.arr_sndT] using! q.arr (Map.UPLink.Arr.snd l m)

end

variable [∀ i, (S i).Total]
variable {l m : F.UPLink}

theorem cmp_send (h : ∀ᶠ i in U, l.src i = m.src i) :
    (q.send l).cmp (q.send m) = T.arr (l.cmp m) := by
  refine (arr_cmp ?_).unique ?_
  · exact (q.tendsto.eventually h).mono fun i hi => congrArg (S i).ob hi
  · simpa only [Map.arr_idT] using! q.arr (arr_cmp h)

theorem injective_on [T.Total] [T.Faithful] (hs : l.src = m.src)
    (ht : l.tgt = m.tgt) (e : q.send l = q.send m) : l = m := by
  refine eq_of_cmp hs ?_
  have a : T.arr (l.cmp m) = T.arr l.tgt.id := by
    rw [← q.cmp_send (Eventually.of_forall (congrFun hs)), ← e, cmp_self, T.arr_idT]
    rfl
  exact Map.Faithful.inj (by wt) (by wt) (by wt) a

variable [T.Total] [∀ i, (S i).PP] [T.PP]
variable [F.Total] [F.PP] [G.PP] [∀ i, (C i).Reg] [D.Reg]

variable [G.Total]

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
