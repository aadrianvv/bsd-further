/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.StableScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable {z : Station} {g : Scale} {s t : Slot}
variable {U : (z.X s).Sub} {V : (z.X t).Sub}

namespace ScalarStable

end ScalarStable

namespace Stable

theorem res_image (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.Stable t g ((z.res s t).image U) :=
  h.image (fun x => (z.res_rad hs ht x).symm) fun _ _ => (z.res_ver hs ht (by trop)).symm

end Stable
end Station
end OAI.NumberTheory.RankCircuits.Square
