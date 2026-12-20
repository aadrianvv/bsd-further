/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: freeze a bounded history. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Hist

@[internal] def prev (h : Hist) : Hist := ★(h.dropLast)

@[internal] def cmd (h : Hist) : Cmd :=
  ★[z:=Cmd.tap Tag.baseRow 0](h.getLast?.getD z)

@[simp] theorem prev_snoc (h : Hist) (c) : (h.snoc c).prev = h := by standardize; simp
@[simp] theorem cmd_snoc (h : Hist) (c) : (h.snoc c).cmd = c := by standardize; simp
@[simp] theorem len_prev (h : Hist) : h.prev.len = h.len-1 := by standardize; simp

variable {G : Scale} [Fact (topS ≤ G)]

def budget (h : Hist) : G.R :=
  1 + G.res ((min h.len histCap : ℕˢ) : ℝˢ)

@[legal] theorem legal_budget : Legal (budget (G := G)) := by
  change Legal (fun h : Hist => 1 + G.res' ((min h.len histCap : ℕˢ) : ℝˢ)
    ((show topS.Mod _ by xrtrop +cash).mono Fact.out))
  legal

private theorem budget_pos (h : Hist) : (1 : G.R) ≤ h.budget := by
  have : G.Mod ((min h.len histCap : ℕˢ) : ℝˢ) := (show topS.Mod _ by xrtrop +cash).mono Fact.out
  unfold budget; xrtrop +cash
private theorem budget_lt {h : Hist} (p : h.OK ∧ 0 < h.len) : (h.prev.budget : G.R) < h.budget := by
  have : G.Mod (histCap : ℝˢ) := (show topS.Mod _ by xrtrop +cash).mono Fact.out
  unfold budget; rw [len_prev]; xrtrop +cash unfold [OK]

abbrev Position := HFin (histCap+1)
instance : G.Small Position := Scale.small_hFin ((show topS.Mod _ by xrtrop +cash).mono Fact.out)
instance : Testable Position := Scale.Small.testable topS _

@[internal] def pos (h : Hist) : Position :=
  ★[b := histCap](⟨min h.length b,by omega⟩)

instance : Nonempty Position := ⟨empty.pos⟩

@[internal] def atPos (h : Hist) (i : Position) := h.take (hval i)

theorem at_pos {h : Hist} (ok : h.OK) : h.atPos h.pos = h := by
  standardize with ok
  simp [min_eq_left ok]

theorem at_snoc (h : Hist) (c i) :
    (h.snoc c).atPos (h.atPos i).pos = h.atPos i := by
  standardize
  have ti := i.isLt
  simp [List.take_append]
  omega

theorem at_pos_prev (h : Hist) (i) :
    h.atPos (h.atPos i).prev.pos = (h.atPos i).prev := by
  standardize
  have ti := i.isLt
  simp [List.dropLast_eq_take]
  rw [List.take_take]
  congr 1
  omega

end Hist
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {G : Scale} [Fact (topS ≤ G)] {A : Arena G} [A.BoxCompact] {E : EC.Env} {V : A.Obj}
variable (D : Instrument E V)

open Hist

open Classical in
def skip (S : V.Pt) (Y : Position → V.Pt) (h : Hist) : V.Pt :=
  if h.OK ∧ 0 < h.len then
    D.advance (wick h.prev.retire) h.cmd (Y h.prev.pos)
  else S

def rewind (S : V.Pt) (h : Hist) (Y : Position → V.Pt) (i) := D.skip S Y (h.atPos i)

@[legal] theorem legal_rewind : Legal (@rewind G _ A _ E V) := by unfold rewind skip; legal

def timeline (S : V.Pt) (h : Hist) := frozen (D.rewind S h)

/-- State after history h from seed S. -/
def start (S : V.Pt) (h : Hist) := D.timeline S h h.pos

theorem rewinds (S : V.Pt) (h : Hist) (b) (p : 0 ≤ b) (x : S.box b) :
    Contracts (D.rewind S h) b (fun i => (h.atPos i).budget) where
  nonneg := p
  box Y y h := by
    unfold rewind skip
    split
    · exact D.advance_box _ _ _ p (y _)
    exact x
  lo _ := Hist.budget_pos _
  strict Y Z k pos le i := by
    unfold rewind skip
    split
    · rename_i ok
      refine lt_of_le_of_lt ((D.advance_d ..).trans (le _)) ?_
      rw [at_pos_prev]
      exact mul_lt_mul_of_pos_right (Hist.budget_lt ok) pos
    rw [Pt.d_self]
    cash [Hist.budget_pos (G := G) (h.atPos i)]

section
variable {I : NSA.Obj.{3}} {D : I → Instrument E V} {x : I → V.Pt} {h : I → Hist}

@[rich] theorem rich_duoseg {r : I → Row} {y : I → Duo}
    (hD : Petit D) (l : Petit r) (k : Petit y) (hx : Richly x) :
    Richly (fun i => (D i).duoseg (r i) (y i) (x i)) := by
  change Richly (fun i => ((D i).single (r i) (y i).a (x i)).seg
    ((D i).single (r i) (y i).b (x i)) (G.res' (y i).ratio (by trop)))
  unfold single; rich

@[rich] theorem rich_advance {a : I → Marker} {c : I → Cmd}
    (hD : Petit D) (l : Petit a) (k : Petit c) (hx : Richly x) :
    Richly (fun i => (D i).advance (a i) (c i) (x i)) := by
  unfold advance pulse stage; rich

@[rich] theorem rich_rewind {y : I → Position → V.Pt}
    (hD : Petit D) (hx : Richly x) (l : Petit h) (hy : Richly y) :
    Richly (fun i => (D i).rewind (x i) (h i) (y i)) := by
  unfold rewind skip; rich

@[rich] theorem rich_timeline (hD : Petit D) (hx : Richly x) (l : Petit h) :
    Richly (fun i => (D i).timeline (x i) (h i)) := by
  obtain ⟨b,p,t⟩ := Pt.bounded_large (by legal) hx.legal
  exact (Contracts.family (fun i => (D i).rewind (x i) (h i)) b p _
    (by rich) (by rich) (fun i => (D i).rewinds (x i) (h i) _ p (t i)) (by rich)).1
end

@[legal] theorem legal_timeline : Legal (@timeline G _ A _ E V) := by
  legal_intro P D hD S hS h lh
  apply plot_iff_legal.mpr
  apply Richly.legal
  rich

@[legal] theorem legal_start : Legal (@start G _ A _ E V) := by unfold start; legal

variable (S : V.Pt)

theorem timeline_eq (h i) :
    D.timeline S h i = D.skip S (D.timeline S h) (h.atPos i) := by
  obtain ⟨b,p,t⟩ := S.exists_box
  exact congrFun ((D.rewinds S h _ p t).fixed (by legal) (by legal) (by rich)).1 _

theorem timeline_snoc (h : Hist) (c) :
    D.timeline S h = fun i => D.timeline S (h.snoc c) (h.atPos i).pos := by
  obtain ⟨b,p,t⟩ := S.exists_box
  refine (D.rewinds S h _ p t).frozen_eq (by legal) (by legal) (by legal) ?_
  funext i
  rw [timeline_eq,at_snoc]
  simp only [rewind,skip,at_pos_prev]

@[simp] theorem start_empty : D.start S .empty = S := by
  rw [start,timeline_eq]
  simp [skip,atPos]

theorem start_snoc {h : Hist} {c} (o : (h.snoc c).OK) :
    D.start S (h.snoc c) = D.advance (wick h.retire) c (D.start S h) := by
  unfold start
  rw [timeline_eq,at_pos o,skip,ite_eq_left ⟨o,by rw [Hist.len_snoc]; xrtrop +cash⟩]
  rw [prev_snoc,cmd_snoc,timeline_snoc _ _ h c]
  simp only [at_pos (o.of_prefix (snoc_prefix h c))]

/-- Activate after a history. -/
def activate (h : Hist) (f : Fuel) := D.stage f (D.start S h)

@[legal] theorem legal_activate : Legal (@activate G _ A _ E V) := by unfold activate; legal

end OAI.NumberTheory.RankCircuits.Harp.Instrument
