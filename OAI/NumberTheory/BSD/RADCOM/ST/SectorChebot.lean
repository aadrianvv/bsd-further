/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Frob
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
import OAI.NumberTheory.ShaFiniteness.Green.Embeddings

/-!
# Chebotarev in log windows: restriction to subfields; sectors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Filter Topology Set

namespace OAI.NumberTheory.BSD.RADCOM

namespace LogChebot

open OAI.NumberTheory.RankCircuits Module
open scoped BigOperators Classical

variable [LogChebot]

section General

variable {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Field F] [NumberField F]

lemma expect_emb_comp (i : K →+* F) (g : Gal(K/ℚ)) :
    LogDensity
      (fun p ↦ 𝔼 σ : FinEmb F p, if frobeniusAt (σ.comp i) = g then pWeight p else 0)
      (1 / finrank ℚ K) := by
  have h := (density g).const_mul (finrank ℚ K : ℝ)⁻¹
  rw [mul_one, ← one_div] at h
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  beta_reduce
  rw [OAI.NumberTheory.ShaFiniteness.expect_embeddings_restrict i
      (fun σ : FinEmb K p ↦ if frobeniusAt σ = g then pWeight p else 0)]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_mul_eq_mul_div, one_mul]

end General

variable {K F : NF} [IsGalois ℚ K]

end LogChebot
end OAI.NumberTheory.BSD.RADCOM
