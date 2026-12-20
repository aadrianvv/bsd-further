/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Mesh
public import OAI.NumberTheory.RankCircuits.NSA.RSum

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


namespace Mesh

variable (P : Mesh) {G : Scale}

instance : G.ModMass P.measure := ⟨by trop only [P.finite]⟩

lemma weigh_r [G.Small P.I] (f : P.I → G.R) (hf : Legal f) :
    reval P.measure f = Scale.sum (fun i => G.res P.ℓ * f i) := by
  have hl : G.Mod P.ℓ := by trop only [P.short]
  obtain ⟨g,hg,rfl⟩ := hf.liftRes
  simp_rw [← Scale.res_mul hl (hg _)]
  rw [reval_res _ (by legal) hg, Scale.sum_res (by legal) (fun i => hl.mul (hg i)),
    P.weigh _ (by legal)]

lemma span_le_r (F : P.I → ℝ) (hb : HSpan.Bdd F) (f : P.I → G.R) (hf : Legal f)
    (h : ∀ i, G.ofReal (F i) ≤ₐ[2] f i) :
    G.ofReal (P.span.eval F) ≤ₐ[2] reval P.measure f := by
  obtain ⟨g,hg⟩ := hf.approxRes
  have k i : std (F i) ≤ₐ[2] g i := by rtrop only [hg i,h i]
  rtrop only [P.extends_span _ hb _ (by legal) k, reval_approx P.measure (by legal) hg]
