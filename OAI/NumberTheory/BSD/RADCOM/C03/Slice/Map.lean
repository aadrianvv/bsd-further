/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Lift
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-! Saturated slices under coherent maps. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {s : W.C.Slice} {A : W.C.Ob} {X Y : W.G.Cut}

namespace Map

theorem sat_iff (h : s.Valid) : V.Sat (F.c.slice s) ↔ W.Sat s := by
  constructor
  · intro v
    exact ⟨h,F.bundle_iff.mp v.host,F.bundle_iff.mp v.obj,
      (F.saturated_iff h.hi_le).mp (by rw [← h.hi_map F.c]; exact v.hi)⟩
  · intro w
    exact ⟨h.map _, F.bundle w.host, F.bundle w.obj,
      by rw [h.hi_map F.c]; exact F.saturated w.hi⟩

@[wt] theorem sat (h : W.Sat s) : V.Sat (F.c.slice s) :=
  (F.sat_iff h.valid).mpr h

theorem eta_slice (s : W.C.Slice) :
    V.η.slice (F.c.slice s) = F.g.slice (W.η.slice s) :=
  Slice.ext (F.eta_ob _) (F.eta_ob _) (F.eta_ob _) (F.eta_arr _) (F.eta_arr _)

end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
