/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Map
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

variable {K : Label X.End β} {N : Label Y.End β}
variable {l : F.Link}

namespace Link.MapsLabel

variable {J : Label X.End (α × β)} {J' : Label Y.End (α × β)}

variable [F.PP] [F.LengthPreserving]

end Link.MapsLabel

variable [Nonempty α]
variable [C.Tensor] [C.Rectangle] [C.ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
variable {K' : Label X'.End β} {N' : Label Y'.End β}
variable {l' : F.Link}

namespace Link.MapsLabel

lemma tensorRight (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l * l').MapsLabel (L.tensorRight X') (M.tensorRight Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by rwₒ [Label.proj_tensorRight, Label.proj_tensorRight,
    l.arr_mul _ _ _ (L.on_proj _), h.proj, arr_id]⟩

lemma tensorLeft (h : l.MapsLabel L M) (hx : l'.src = X') (hy : l'.tgt = Y') :
    (l' * l).MapsLabel (L.tensorLeft X') (M.tensorLeft Y') := by
  subst X'; subst Y'; obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨rfl, rfl, fun s ↦ by rwₒ [Label.proj_tensorLeft, Label.proj_tensorLeft,
    l'.arr_mul _ _ _ (by wt) (L.on_proj _), h.proj, arr_id]⟩

end Link.MapsLabel

variable (F) [F.PP] [F.LengthPreserving]

variable [F.StrictMul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
