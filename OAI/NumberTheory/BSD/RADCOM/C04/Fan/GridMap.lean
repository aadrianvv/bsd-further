/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet

/-!
# Sheet maps respecting kernel partitions

Apply the map calculus for complementary pairs to partitions for the exact
behavior of grid kernels under direct and inverse images.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G ι : Type*} [Finite G] {C : Sheet} {X Y : C.Ob} {f : C.Arr}
variable {u v : C.Cut}

/-- A map of objects with partitions. -/
structure KernelPartMap (X Y : C.Ob) (f : C.Arr) (x y : G → C.Cut) : Prop where
  typed : f :ₒ X ⟶ Y
  source : KernelPart ⊥ X.full x
  target : KernelPart ⊥ Y.full y
  map_le (g) : f.map (x g) ≤ y g

namespace KernelPartMap

variable {x y : G → C.Cut} (h : KernelPartMap X Y f x y)
include h

theorem map_kerSet_le (s) :
    f.map (kerSet X.full x s) ≤ kerSet Y.full y s :=
  le_kerSet (h.typed.tgt ▸ f.map_le_full _) fun _ hi =>
    (f.map_mono (kerSet_le _ _ hi)).trans (h.map_le _)

theorem splitMap (s) :
    SplitMap X Y f (kerSet X.full x s) (kerSet X.full x sᶜ)
      (kerSet Y.full y s) (kerSet Y.full y sᶜ) :=
  ⟨h.typed, h.source.compl s, h.target.compl s, h.map_kerSet_le _, h.map_kerSet_le _⟩

theorem map_kerSet (s) :
    f.map (kerSet X.full x s) = f.im ⊓ kerSet Y.full y s :=
  (h.splitMap s).map

theorem comap_kerSet (s) :
    f.comap (kerSet Y.full y s) = f.ker ⊔ kerSet X.full x s :=
  (h.splitMap s).comap

end KernelPartMap

omit [Finite G] in
theorem map_cellKer_le {x y : ι → G → C.Cut} {I : Finset ι}
    (hm : ∀ i ∈ I, ∀ a, f.map (x i a) ≤ y i a) (g) :
    f.map (cellKer ⊥ x I g) ≤ cellKer ⊥ y I g := by
  rw [cellKer, map_fjoin _ f.map_sup, f.map_bot]
  exact fjoin_mono le_rfl fun i _ => hm i i.property _

theorem KernelPartFam.cellMap {x y : ι → G → C.Cut} {I : Finset ι}
    (h : KernelPartFam ⊥ X.full I x) (k : KernelPartFam ⊥ Y.full I y)
    (ht : f :ₒ X ⟶ Y)
    (hm : ∀ i ∈ I, ∀ a, f.map (x i a) ≤ y i a) :
    KernelPartMap X Y f (cellKer ⊥ x I) (cellKer ⊥ y I) :=
  ⟨ht, h.cell (Set.Subset.refl _), k.cell (Set.Subset.refl _), map_cellKer_le hm⟩

variable {E : Curve}
open PacketGrid

namespace FanFamMap

variable {a : ι → ℝ} {P Q : ι → E.dyadic → ℝ → C.Cut} {I : Finset ι}
variable (h : FanFamMap X Y f I a P Q)
include h

theorem gridCell (n) :
    KernelPartMap X Y f (cell ⊥ a P I n) (cell ⊥ a Q I n) :=
  (h.source.gridFam n).cellMap (h.target.gridFam n) h.typed
    fun _ hi _ => h.map_le hi ..

theorem map_grid (n c) :
    f.map (ker ⊥ X.full a P I n c) = f.im ⊓ ker ⊥ Y.full a Q I n c :=
  (h.gridCell n).map_kerSet c

theorem comap_grid (n c) :
    f.comap (ker ⊥ Y.full a Q I n c) = f.ker ⊔ ker ⊥ X.full a P I n c :=
  (h.gridCell n).comap_kerSet c

theorem map_grid_of_epi (he : f.Epi) (n c) :
    f.map (ker ⊥ X.full a P I n c) = ker ⊥ Y.full a Q I n c := by
  rw [h.map_grid, show f.im = f.tgt.full from he, h.typed.tgt,
    inf_eq_right.mpr (ker_le_hi ..)]

theorem comap_grid_of_mono (hm : f.Mono) (n c) :
    f.comap (ker ⊥ Y.full a Q I n c) = ker ⊥ X.full a P I n c := by
  rw [h.comap_grid, show f.ker = ⊥ from hm, bot_sup_eq]

end FanFamMap
end OAI.NumberTheory.BSD.RADCOM
