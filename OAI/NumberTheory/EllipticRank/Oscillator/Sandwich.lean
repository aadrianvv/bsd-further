/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open Growth
variable {g : Scale} {I : Obj} [HFinite I] [Nonempty I] [Testable I]

theorem ravg_trap (f : I → g.R) (l : Legal f := by legal) :
    ∃ i j, f i ≤ ravg f ∧ ravg f ≤ f j := by
  obtain ⟨i,m⟩ := l.exists_min
  obtain ⟨j,n⟩ := l.exists_max
  exact ⟨i,j,
    (ravg_const (I:=I) _).symm.trans_le (ravg_mono (by legal) l m),
    (ravg_mono (h:=fun _ => f j) l (by legal) n).trans_eq (ravg_const _)⟩

theorem ravg_tiny {f : I → g.R} {a : Scale} (h : ∀ i, a.Tiny (f i).val)
    (_ag : a ≤ g := by trop) (l : Legal f := by legal) : a.Tiny (ravg f).val := by
  obtain ⟨i,j,_,_⟩ := ravg_trap f l
  rtrop [h i, h j]

end OAI.NumberTheory.RankCircuits.NSA
