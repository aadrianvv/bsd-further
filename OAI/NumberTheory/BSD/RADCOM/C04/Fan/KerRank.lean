/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerCell
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import Mathlib.Tactic.Ring

/-!
# Mapping and measuring partitions; partitions of fans

Interval lattice maps preserve kernel partitions. With a valuation we
get additivity of codimensions.

Picking a list of distinct labels in a fan and depths totaling the span
gives such a partition. For a fan family this gives a cell decomposition
with the expected lengths, including inside any stable cut.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M G Λ ι : Type*} [Lattice L] [Lattice M]
variable {lo hi u v : L} {lo' hi' : M}

section Map

variable [Finite G] {f : L → M} {x : G → L} {y : G → M}

theorem LatMapOn.kerSet (hf : LatMapOn lo hi lo' hi' f)
    (hle : lo ≤ hi) (hx : ∀ i, x i ∈ Icc lo hi) (he : ∀ i, f (x i) = y i) (s) :
    f (kerSet hi x s) = kerSet hi' y s := by
  rw [OAI.NumberTheory.BSD.RADCOM.kerSet, hf.fmeet (right_mem_Icc.mpr hle) (fun i _ => hx i), hf.hi]
  exact fmeet_congr fun _ _ => he _

namespace KernelPart

variable (h : KernelPart lo hi x) (hf : LatMapOn lo hi lo' hi' f)
  (he : ∀ i, f (x i) = y i)
include h hf he

theorem map_kerSet (s) :
    f (kerSet hi x s) = kerSet hi' y s :=
  hf.kerSet h.le h.mem he s

theorem map : KernelPart lo' hi' y where
  le := hf.le h.le
  mem i := he i ▸ hf.mem (h.mem i)
  univ := by rw [← h.map_kerSet hf he, h.univ, hf.lo]
  sup i := by
    rw [← he, ← h.map_kerSet hf he, ← hf.sup (h.mem i) (h.mem_kerSet _), h.sup, hf.hi]

theorem map_stable (hu : KerStable lo hi x u) :
    KerStable lo' hi' y (f u) where
  mem := hf.mem hu.mem
  splits i := by
    rw [← he, ← h.map_kerSet hf he]
    exact (hu.splits i).map hf (h.mem i) (h.mem_kerSet _)

end KernelPart

namespace KernelPartFam

variable {x : ι → G → L} {y : ι → G → M} {s : Set ι} {I : Finset ι}
variable (h : KernelPartFam lo hi s x) (hf : LatMapOn lo hi lo' hi' f)
  (he : ∀ i ∈ s, ∀ a, f (x i a) = y i a)
include h hf he

theorem map : KernelPartFam lo' hi' s y where
  le := hf.le h.le
  part hi := (h.part hi).map hf (he _ hi)
  stable hi hj hne a := he _ hj a ▸
    (h.part hi).map_stable hf (he _ hi) (h.stable hi hj hne a)

end KernelPartFam
end Map

namespace KernelPart

variable [Finite G] {r : L → ℝ} {x : G → L}
  (h : KernelPart lo hi x) (hr : IsValOn lo hi r)
include h hr

end KernelPart

section Single

variable [Fintype G] {P : G → ℝ → L} {a : ℝ} {d : G → ℝ}

/-- Choosing a partition by depths on a finite label set. One can first use
`IsFan.comp` to take a subset of labels. -/
theorem fanPair_kerSet (hi : L) (P : G → ℝ → L) (hd : ∀ i, 0 ≤ d i)
    (ht : ∑ i, d i = a) (s : Set G) :
    FanPair hi a P (kerSet hi (fun i => P i (d i)) s)
      (kerSet hi (fun i => P i (d i)) sᶜ) := by
  classical
  unfold kerSet
  rw [show sᶜ.toFinite.toFinset = Finset.univ \ s.toFinite.toFinset by ext; simp; rfl]
  exact .sdiff (Finset.subset_univ _) (fun i _ => hd i) ht

namespace IsFan

variable (h : IsFan lo hi a P) (hd : ∀ i, 0 ≤ d i) (ht : ∑ i, d i = a)
include h hd ht

theorem pair_kerAtom (i) :
    FanPair hi a P (P i (d i)) (kerAtom hi (fun i => P i (d i)) i) := by
  have hp := fanPair_kerSet hi P hd ht {i}
  rw [kerSet_singleton, inf_eq_left.mpr (h.mem i _).2] at hp
  exact hp

theorem part : KernelPart lo hi (fun i => P i (d i)) where
  le := h.le
  mem i := h.mem ..
  univ := by
    have he := (h.compl (fanPair_kerSet hi P hd ht univ)).inf
    rwa [compl_univ, kerSet_empty, inf_eq_left.mpr (kerSet_le_hi ..)] at he
  sup i := (h.compl (h.pair_kerAtom hd ht i)).sup

theorem kerStable (hu : FanStable lo hi a P u) :
    KerStable lo hi (fun i => P i (d i)) u :=
  ⟨hu.mem, fun i => hu.splits (h.pair_kerAtom hd ht i)⟩

end IsFan
end Single

namespace IsFanFam

variable {a : ι → ℝ} {s : Set ι}

section Finite

variable [Fintype G] {P : ι → G → ℝ → L} {d : ι → G → ℝ}
variable (h : IsFanFam lo hi s a P) (hd : ∀ i ∈ s, ∀ g, 0 ≤ d i g)
  (ht : ∀ i ∈ s, ∑ g, d i g = a i)
include h hd ht

end Finite

end IsFanFam
end OAI.NumberTheory.BSD.RADCOM
