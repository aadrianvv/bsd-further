/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.BarDye
public import OAI.NumberTheory.RankCircuits.WFlags.Home

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Square.Station

variable (z : Station)

/-- Slot-local bar reduction of subspace. -/
abbrev barRed (s : Slot) (p : HPrime) (m : Mode) :=
  (z.home s m).barRed p

/-- Slot-local bar reduction of flag. -/
abbrev barDy (s : Slot) (p : HPrime) (m : Mode) :=
  (z.home s m).barDy p

/-- CutMap on slot to local bar. -/
abbrev barDye (s : Slot) {p : HPrime} (hp : z.Has p) (m : Mode) :=
  (z.home s m).barDye hp

@[legal] theorem legal_barDy : Legal z.barDy := by unfold barDy; legal

variable {s : Slot} {p : HPrime} {h : z.G.R}

theorem cut_barDy (hp : z.Has p) (m : Mode) (F : (z.X s).Flag) (r) :
    (z.barDy s p m h F).cut r = z.barRed s p m h (F.cut r) :=
  (z.home s m).cut_barDy _ _ hp _


theorem barDye_homothetic (hp : z.Has p) (l : 0 ≤ h) (u : h ≤ z.G.res z.bar) (m : Mode) :
    (z.barDye s hp m h).Homothetic h :=
  (z.home s m).barDye_homothetic hp l u
