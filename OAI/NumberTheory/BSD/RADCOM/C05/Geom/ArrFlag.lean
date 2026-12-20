/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Transport of flags by arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {X Y Z : C.Ob} {f g : C.Arr}

/-- Pushing flags along an epi. `(e.via h).cut` computes the cuts; see
`Via` API for further methods (e.g. `.simple`, `.map_dil`, `.dist_map_le`). -/
theorem Epi.via (e : f.Epi) (h : f :ₒ X ⟶ Y) :
    Via 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  nonneg := zero_le_one
  bot := map_bot _
  top := (map_full h.src).trans (e.trans (congrArg Ob.full h.tgt))
  gap_f _ _ := by rw [one_mul]; exact gap_map_le ..
  eq _ := rfl

theorem Iso.via (i : f.Iso) (h : f :ₒ X ⟶ Y) :
    ViaEmbed 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  toVia := i.epi.via h
  len_f ha := by rw [one_mul]; apply i.mono.len_map; rwa [h.src]
  inf_f _ _ := i.mono.map_inf ..

@[simp] theorem pushFlag_id (x : X.Flag) : X.id.pushFlag X x = x :=
  Ob.ofCuts_eq fun t => by rw [Ob.map_id, inf_eq_left.mpr (x.atCut_le t)]

theorem pushFlag_comp (hf : f :ₒ X ⟶ Y) (e : f.Epi) (x : X.Flag) :
    (g ⊚ f).pushFlag Z x = g.pushFlag Z (f.pushFlag Y x) := by
  rw [pushFlag, pushFlag]
  apply congrArg
  funext t
  rw [map_comp, (e.via hf).cut]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
