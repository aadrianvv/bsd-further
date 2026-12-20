/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.RackMap

/-!
# Transport of restrictions along strong extensions

The functor on R is strict (additive, and preserves distinguished
subobjects and quotients), exact and length-preserving, literally
commuting with vertex evaluations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Transport of restriction laws. -/
class RFTransport : Prop where
  map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.IsRF P → (F.c.table X).IsRF P
  reflect {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.Valid → (F.c.table X).IsRF P → X.IsRF P

namespace Coh.Strong

variable [RFTransport] {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.Here] (P : GoodSet) [W.RRegular P] [V.RRegular P]

theorem allows : (W.rack P).Allows (V.rack P) F.c :=
  fun X => RFTransport.map F (W.isRF X)

/-- The functor on restrictions. -/
def rf : (W.R P).Map (V.R P) := (F.allows P).map

instance : (F.rf P).Total := by unfold rf; infer_instance
instance : (F.rf P).PP := by unfold rf; infer_instance
instance : (F.rf P).StrictAdd := by unfold rf; infer_instance
instance : (F.rf P).StrictSub :=
  inferInstanceAs (F.allows P).map.StrictSub
instance : (F.rf P).StrictQuot :=
  inferInstanceAs (F.allows P).map.StrictQuot

theorem rf_rf (X) : V.rf ((F.rf P).ob X) = F.c.table (W.rf X) :=
  (F.allows P).table_map X

theorem ob_vertex_rf (i X) :
    (V.vertex P i).ob ((F.rf P).ob X) = F.c.ob ((W.vertex P i).ob X) :=
  (F.allows P).pt_map_ob X i

theorem arr_vertex_rf (i X) :
    (V.vertex P i).arr ((F.rf P).arr X) = F.c.arr ((W.vertex P i).arr X) :=
  (F.allows P).pt_map_arr X i

theorem ob_gv_rf (i X) :
    (V.gv P i).ob ((F.rf P).ob X) = F.g.ob ((W.gv P i).ob X) := by
  change V.η.ob ((V.vertex P i).ob _) = _
  rw [ob_vertex_rf, F.eta_ob]
  rfl

theorem arr_gv_rf (i X) :
    (V.gv P i).arr ((F.rf P).arr X) = F.g.arr ((W.gv P i).arr X) := by
  change V.η.arr ((V.vertex P i).arr _) = _
  rw [arr_vertex_rf, F.eta_arr]
  rfl

instance : (F.rf P).LengthPreserving := by
  refine .of_rk fun X _ => ?_
  have h := F.rk ((W.gv P (.tape 1)).ob X)
  rw [← ob_gv_rf, rk_gv, rk_gv] at h
  simpa using h

instance : (F.rf P).Reflects := (F.rf P).reflects_of_length

end Coh.Strong
end OAI.NumberTheory.BSD.RADCOM
