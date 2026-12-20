/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.Lens.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Slot

variable {s m l r : Slot}

theorem RadSub.then_sub (h : l.RadSub m) (k : m.RadSub s) : l.RadSub s :=
  ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩

theorem RadSub.trim_eq_self (h : l.RadSub s) : s.trim l.a l.b = l :=
  (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
    ((s.trim_t ..).trans h.t.symm)

/-- Two-way radial partition. -/
@[internal,trop_unfold] def Sisters (m l r : Slot) :=
  l.a = m.a ∧ l.b = r.a ∧ r.b = m.b ∧ l.t = m.t ∧ r.t = m.t

theorem Sisters.left (p : m.Sisters l r) : l.RadSub m :=
  ⟨p.1.ge,by rw [p.2.1, ←p.2.2.1]; exact r.lt.le,p.2.2.2.1⟩

theorem Sisters.right (p : m.Sisters l r) : r.RadSub m :=
  ⟨by rw [←p.1,←p.2.1]; exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩

variable {G : Scale}

/-- Statistic, additive through g under radial partitions of subarcs of s. -/
structure RadMass (s : Slot) (g : Scale) (F : Slot → G.R) : Prop where
  legal : Legal F
  sisters {m l r : Slot} : m.RadSub s → m.Sisters l r →
    (F l).val + (F r).val =ₐ[g.v] (F m).val

def radCDF (s : Slot) (F : Slot → G.R) (x : ℝˢ) :=
  if s.a < x then F (s.trim s.a x) else 0

@[legal] theorem legal_radCDF : Legal (@radCDF G) := by unfold radCDF; legal

theorem radCDF_a (s : Slot) (F : Slot → G.R) : s.radCDF F s.a = 0 := by simp [radCDF]
namespace RadMass
variable {g : Scale} {F E : Slot → G.R}

theorem congr (h : s.RadMass g F) (q : ∀ t, t.RadSub s → (F t).val =ₐ[g.v] (E t).val)
    (le : Legal E := by legal) : s.RadMass g E where
  legal := le
  sisters hm p := by
    trop only [h.sisters hm p,q _ hm,q _ (p.left.then_sub hm),q _ (p.right.then_sub hm)]

theorem add (h : s.RadMass g F) (k : s.RadMass g E) :
    s.RadMass g (fun t => F t + E t) where
  legal := by have f : Legal F := h.legal; have e : Legal E := k.legal; legal
  sisters m p := by rtrop only [h.sisters m p,k.sisters m p]

theorem sub (h : s.RadMass g F) (k : s.RadMass g E) :
    s.RadMass g (fun t => F t - E t) where
  legal := by have f : Legal F := h.legal; have e : Legal E := k.legal; legal
  sisters m p := by rtrop only [h.sisters m p,k.sisters m p]

theorem increment (h : s.RadMass g F) (t : m.RadSub s) :
    (s.radCDF F m.b).val - (s.radCDF F m.a).val =ₐ[g.v] (F m).val := by
  have b := t.1.trans_lt m.lt
  rw [radCDF,ite_eq_left b]
  rcases t.1.eq_or_lt with a|a
  · rw [←a, radCDF_a, a, t.trim_eq_self]; rtrop
  rw [radCDF,ite_eq_left a]
  obtain ⟨x,y⟩ := Cell.trim (s:=s) ⟨le_rfl,a.le,m.lt.le.trans t.2.1⟩ a
  obtain ⟨u,v⟩ := Cell.trim (s:=s) ⟨le_rfl,b.le,t.2.1⟩ b
  have p : (s.trim s.a m.b).Sisters (s.trim s.a m.a) m :=
    ⟨x.trans u.symm,y,v.symm,by rw [trim_t,trim_t],by rw [trim_t,t.t]⟩
  trop only [h.sisters (RadSub.trim ..) p]

end RadMass
end Slot
end OAI.NumberTheory.RankCircuits.Square
