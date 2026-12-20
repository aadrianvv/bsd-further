/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-!
# Intervals and isogenies
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B D : W.C.Ob} {f g : W.C.Arr} {X Y Z : W.G.Cut}

namespace Isogeny

variable (hf : W.Isogeny A B f)
include hf

theorem map_comap (hy : W.Host B Y) :
    (W.η.arr f).map ((W.η.arr f).comap Y) = Y :=
  hf.generic.epi.map_comap (by rw [(W.η.arr_on hf.on).tgt]; exact hy.le)

theorem reg_map (hx : W.Reg A X) :
    W.Reg B ((W.η.arr f).map X) :=
  hx.map hf.target hf.on

theorem reg_comap (hy : W.Reg B Y) :
    W.Reg A ((W.η.arr f).comap Y) :=
  hy.comap hf.source hf.on

theorem le_deg_map (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) :=
  hx.le_deg_map hf.on hf.mono

theorem deg_map_diff (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) - W.deg A X = W.cutLoss f X ⊥ := by
  rw [W.cutLoss_eq hf.on, Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq, sup_bot_eq,
    hx.bundle.deg_bot, hf.target.deg_bot, zero_add, sub_zero]

theorem deg_map_diff_sub {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    (W.deg B ((W.η.arr f).map X') - W.deg A X') -
      (W.deg B ((W.η.arr f).map X) - W.deg A X) =
      W.cutLoss f X' ((W.η.arr f).map X) := by
  rw [hf.deg_map_diff hx', hf.deg_map_diff hx,
      W.cutLoss_split' le _ (hf.on.src.symm ▸ hx.le), sup_bot_eq, add_sub_cancel_left]
  rw [Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq]
  exact bot_le

theorem deg_map_diff_mono {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    W.deg B ((W.η.arr f).map X) - W.deg A X ≤
      W.deg B ((W.η.arr f).map X') - W.deg A X' := by
  rw [← sub_nonneg, hf.deg_map_diff_sub hx hx' le]
  exact W.cutLoss_nonneg hf.on hx' (hf.reg_map hx)

theorem preMap [W.Strict] (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.Isogeny (W.pre A X) (W.pre B Y) (W.preMap f X Y) := by
  subst Y
  have hy := hf.reg_map hx
  refine ⟨hx.bundle_pre, hy.bundle_pre, W.preMap_on hf.on .., ?_⟩
  rw [W.eta_preMap hf.on hx hy le_rfl]
  exact hf.generic.subMap rfl

theorem postMap [W.Strict] (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.Isogeny (W.post A X) (W.post B Y) (W.postMap f X Y) := by
  subst Y
  have hy := hf.reg_map hx
  refine ⟨hx.bundle_post, hy.bundle_post, W.postMap_on hf.on .., ?_⟩
  rw [W.eta_postMap hf.on hx hy le_rfl]
  exact hf.generic.quotMap (by rw [(W.η.arr_on hf.on).src]; exact hx.le) rfl

end Isogeny

end OAI.NumberTheory.BSD.RADCOM.Coh
