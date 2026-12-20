/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

/-!
# Flags on a finite grid: topology and push
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

variable {X Y : Type*} [Flags X] [Flags Y]
variable {g : Levels} {x y : X} {f : Obj X → Obj Y} {c : ℝ}

namespace Levels

namespace Supports

end Supports

lemma tendsto_of_samples {ι : Type*} {l : Filter ι} {u : ι → X}
    (hx : g.Supports x) (hu : ∀ᶠ i in l, g.Supports (u i))
    (h : ∀ j : Fin g.n,
      Tendsto (fun i => cut (u i) (g j.succ)) l (𝓝 (cut x (g j.succ)))) :
    Tendsto u l (𝓝 x) := by
  have hd : Tendsto (fun i => d1 (u i) x) l (𝓝 0) := by
    have k := tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (g.jump j)
    simp only [mul_zero, Finset.sum_const_zero] at k
    exact k.congr' (hu.mono fun _ hi => (hi.d1_eq hx).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  have k := (hd.const_mul (g.hi - g.lo)).sqrt
  rw [mul_zero, Real.sqrt_zero] at k
  exact squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (hu.mono fun _ hi => Real.le_sqrt_of_sq_le (dist_sq_cap hi.cap hx.cap)) k

variable (g)

lemma continuous_extend {L : Type*} [RankLat L] (t : ℝ) :
    Continuous fun a : Fin g.n → L => g.extend a t := by
  simp_rw [extend, ← Finset.sup_univ_eq_iSup]
  apply Continuous.finset_sup_apply
  intro i _
  by_cases h : t ≤ g i
  · simp only [h, iSup_pos]
    cases i using Fin.cases <;> simp [continuous_apply, continuous_const]
  · simp [h, continuous_const]

lemma continuous_cut_flag (t : ℝ) : Continuous fun a => cut (g.flag a : X) t := by
  simp_rw [cut_flag_eq]
  exact g.continuous_extend t

lemma continuous_flag : Continuous (g.flag : _ → X) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_of_samples (g.supports_flag _) (.of_forall g.supports_flag)
    (fun _ => (g.continuous_cut_flag _).tendsto a)

end Levels

lemma Simple.push (hx : Simple x) (hf : Push c f) : Simple (push f x : Y) := by
  obtain ⟨_, h⟩ := hx.levels
  exact (h.push hf).simple

end OAI.NumberTheory.ShaFiniteness
