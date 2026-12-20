/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Grid
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerRank

/-!
# Grid calculations

For a compatible fan family we get an exact cell decomposition: choose a
dyadic grid, assign equal depths giving a partition on each axis; these fuse
to give the decomposition for the multidimensional grid of all axes.
Thus grid kernels give a lattice anti-map, satisfy the cylinder rule, induce
exactly for subintervals by stable cuts, and have expected lengths there.

Also raw transfer lemmas independent of fan hypotheses.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M N ι : Type*} [Lattice L] [Lattice M] [Lattice N] {E : Curve}
variable {lo hi u : L}

namespace PacketGrid

section Depth

variable {a : ℝ}

theorem depth_pos (ha : 0 < a) (n) : 0 < depth a n :=
  div_pos ha (by positivity)

theorem depth_sum (E : Curve) (a : ℝ) (n) :
    ∑ _ : E.grid (2 ^ n), depth a n = a := by
  rw [Finset.sum_const, Finset.card_univ, Curve.card_grid, nsmul_eq_mul, depth]
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

end Depth

section Raw

variable {a b k : ι → ℝ} {P : ι → E.dyadic → ℝ → L}
  {I : Finset ι} {n : ℕ} {c : Set (I → E.grid (2 ^ n))}

section Rel

variable {lo' hi' : M} {lo'' hi'' : N}
  {Q : ι → E.dyadic → ℝ → M} {S : ι → E.dyadic → ℝ → N}

theorem map_ker {f : L → M} (hf : LatMapOn lo hi lo' hi' f)
    (hle : lo ≤ hi) (hm : ∀ i ∈ I, ∀ g, single (a i) (P i) n g ∈ Icc lo hi)
    (hp : ∀ i ∈ I, ∀ g, f (single (a i) (P i) n g) = single (b i) (Q i) n g) :
    f (ker lo hi a P I n c) = ker lo' hi' b Q I n c := by
  apply hf.kerSet hle
  · intro g
    exact fjoin_mem_Icc (left_mem_Icc.mpr hle) (fun i _ => hm i i.property _)
  intro g
  unfold cell cellKer
  rw [hf.fjoin (left_mem_Icc.mpr hle)
    (fun (i : I) _ => hm i i.property (g i)), hf.lo]
  exact fjoin_congr fun i _ => hp i i.property _

end Rel

theorem ker_congr {Q : ι → E.dyadic → ℝ → L}
    (hp : ∀ i ∈ I, ∀ g, single (a i) (P i) n g = single (b i) (Q i) n g) :
    ker lo hi a P I n c = ker lo hi b Q I n c :=
  kerSet_congr fun _ _ => cellKer_congr _ _ _ _ hp

variable {g : I → E.grid (2 ^ n)}

theorem cell_le_iff :
    cell lo a P I n g ≤ u ↔
    lo ≤ u ∧ ∀ i : I, single (a i) (P i) n (g i) ≤ u :=
  cellKer_le_iff

variable (lo hi a P I n)

@[simp] theorem ker_le_hi (c) : ker lo hi a P I n c ≤ hi := kerSet_le_hi ..

@[simp] theorem ker_empty : ker lo hi a P I n ∅ = hi := kerSet_empty ..

theorem ker_union (c d) :
    ker lo hi a P I n (c ∪ d) = ker lo hi a P I n c ⊓ ker lo hi a P I n d :=
  kerSet_union ..

theorem ker_singleton' (g) :
    ker lo hi a P I n {g} = cell lo a P I n g ⊓ hi :=
  kerSet_singleton ..

end Raw

end PacketGrid

open PacketGrid

namespace IsFan

variable {a : ℝ} {P : E.dyadic → ℝ → L} (h : IsFan lo hi a P)
include h

theorem gridSingle (n) : KernelPart lo hi (single a P n) :=
  (h.comp _ (injective_label E n)).part (fun _ => (depth_pos h.pos n).le) (depth_sum ..)

theorem gridSingle_stable (hu : FanStable lo hi a P u) (n) :
    KerStable lo hi (single a P n) u :=
  (h.comp _ (injective_label E n)).kerStable (fun _ => (depth_pos h.pos n).le)
    (depth_sum ..) (hu.comp _ (injective_label E n))

end IsFan

namespace IsFanFam

variable {a : ι → ℝ} {P : ι → E.dyadic → ℝ → L}

section Family
variable {s : Set ι} (h : IsFanFam lo hi s a P)
include h

theorem gridFam (n) :
    KernelPartFam lo hi s (fun i => single (a i) (P i) n) :=
  ⟨h.le, fun hi => (h.fan hi).gridSingle n,
    fun hi hj hn _ => (h.fan hi).gridSingle_stable (h.stable hi hj hn ..) n⟩

theorem gridFam_stable (hu : FamStable lo hi s a P u) (n) :
    FamKerStable lo hi s (fun i => single (a i) (P i) n) u :=
  ⟨hu.mem, fun hi => (h.fan hi).gridSingle_stable (hu.stable hi) n⟩

end Family

variable [IsModularLattice L] {I : Finset ι}
variable (h : IsFanFam lo hi I a P)
include h

/-- Partition by grid cells. In these lemmas the fan family is already
restricted to the set of axes used by the grid. Use `IsFanFam.subset`. -/
theorem gridCell (n) :
    KernelPart lo hi (cell lo a P I n) :=
  (h.gridFam n).cell (Subset.refl _)

theorem gridCell_stable (hu : FamStable lo hi I a P u) (n) :
    KerStable lo hi (cell lo a P I n) u :=
  (h.gridFam n).kerStable_cell (Subset.refl _) (h.gridFam_stable hu n)

theorem grid_univ (n) : ker lo hi a P I n univ = lo :=
  (h.gridCell n).univ

theorem grid_inter (n c d) :
    ker lo hi a P I n (c ∩ d) = ker lo hi a P I n c ⊔ ker lo hi a P I n d :=
  (h.gridCell n).inter c d

theorem grid_fiber (n) (i : I) (x) :
    ker lo hi a P I n {g | g i = x} = single (a i) (P i) n x :=
  (h.gridFam n).kerSet_eval_singleton (Subset.refl _) i x

variable {r : L → ℝ} (hr : IsValOn lo hi r)
include hr

end IsFanFam

end OAI.NumberTheory.BSD.RADCOM
