/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Density of allowed matrices among tinted matrices

Tinted widths on given axes are the closure of allowed ones, likewise for
rectangular substitutions or rows.
-/

public section

open scoped Quaternion
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

lemma Color.isClosed_tintCoeff (c : Color) : IsClosed (c.tintCoeff : Set ℍ) := by
  cases c
  · have : (qReal : Set ℍ) = {x | star x = x} := Set.ext fun _ => mem_qReal_iff_star
    rw [tintCoeff_E, this]
    exact isClosed_eq continuous_star continuous_id
  · have : (qComplex : Set ℍ) = {x | qi * x = x * qi} :=
      Set.ext fun _ => mem_qComplex_iff_comm
    rw [tintCoeff_M, this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma Color.closure_coeff (c : Color) :
    closure (c.coeff : Set ℍ) = c.tintCoeff := by
  refine Set.Subset.antisymm
    (closure_minimal c.coeff_le_tintCoeff c.isClosed_tintCoeff) ?_
  intro x hx
  cases c
  · obtain ⟨a,rfl⟩ := mem_qReal.mp hx
    refine Rat.denseRange_cast.induction_on a ?_ ?_
    · exact isClosed_closure.preimage Quaternion.continuous_coe
    · exact fun r => subset_closure (mem_qRat.mpr ⟨r,(qcoe_ratCast r).symm⟩)
  · let f (p : ℝ × ℝ) : ℍ := p.1 + p.2 * qi
    have hf : Continuous f := (Quaternion.continuous_coe.comp continuous_fst).add
      ((Quaternion.continuous_coe.comp continuous_snd).mul continuous_const)
    have ⟨hj,hk⟩ := mem_qComplex_iff.mp hx
    have he : x = f (x.re,x.imI) := by ext <;> simp [f,hj,hk]
    rw [he]
    refine (Rat.denseRange_cast.prodMap Rat.denseRange_cast).induction_on (x.re,x.imI)
      (p := fun p => f p ∈ closure (qRatI : Set ℍ)) (isClosed_closure.preimage hf) ?_
    rintro ⟨r,t⟩
    exact subset_closure (mem_qRatI.mpr ⟨r,t,by simp [f]⟩)

variable {ι κ C S : Type} [SetLike S ℍ]

namespace QMat

variable {s : Finset ι} {t : Finset κ}

lemma Graded.mem_closure {A : QMat ι κ} {S' : Type} [SetLike S' ℍ]
    {K : C → S} {F : C → S'} {c : ι → C} {d : κ → C}
    [SubringClass S ℍ] (hA : A.Graded F c d)
    (h : ∀ i, (F i : Set ℍ) ⊆ closure (K i : Set ℍ))
    (hs : A.Rows s) (ht : A.Cols t) :
    A ∈ closure {x : QMat ι κ | x.Graded K c d ∧ x.Rows s ∧ x.Cols t} := by
  let G := Graded.addSubgroup K c d ⊓ (supported s t).toAddSubgroup
  change A ∈ G.topologicalClosure
  rw [← sum_single hs ht]
  refine sum_mem fun i hi => sum_mem fun j hj => ?_
  by_cases hij : c i = d j
  · change _ ∈ closure (G : Set (QMat ι κ))
    exact Set.MapsTo.closure (s := (K (c i) : Set ℍ)) (t := (G : Set (QMat ι κ)))
      (fun x hx => ⟨Graded.single hij hx, rows_single hi _ _, cols_single _ hj _⟩)
      (continuous_single i j) (h _ (hA.mem i j))
  · rw [single_eq_zero.mpr (hA.eq_zero hij)]
    exact zero_mem _

lemma Graded.mem_closure_coeff {A : QMat ι κ} {c : ι → Color} {d : κ → Color}
    (hA : A.Graded Color.tintCoeff c d) (hs : A.Rows s) (ht : A.Cols t) :
    A ∈ closure {x : QMat ι κ | x.Graded Color.coeff c d ∧ x.Rows s ∧ x.Cols t} :=
  hA.mem_closure (fun k => (Color.closure_coeff k).ge) hs ht

variable {s : Finset ℕ}

lemma TintRay.mem_closure_ray {v : QRow ℕ} {k} (hv : v.TintRay k) (hs : v.Cols s) :
    v ∈ closure {x : QRow ℕ | x.Ray k ∧ x.Cols s} :=
  closure_mono (by rintro x ⟨h,_,hc⟩; exact ⟨h,hc⟩) (hv.mem_closure_coeff v.rows_univ hs)

end QMat

namespace HMat

variable {s : Finset ι}

lemma Graded.mem_closure {A : HMat ι}
    {K : C → QField} {F : C → S} {c : ι → C}
    (hA : A.Graded F c)
    (h : ∀ i, (F i : Set ℍ) ⊆ closure (K i : Set ℍ))
    (hs : A.On s) :
    A ∈ closure {x : HMat ι | x.Graded K c ∧ x.On s} := by
  have hm := hA.mat.mem_closure h hs.1 hs.2
  have he : A.mat.herm = A := by
    apply mat_injective
    rw [mat_herm,adj_mat,← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← he]
  refine Set.MapsTo.closure ?_ QMat.continuous_herm hm
  rintro x ⟨hx,hxs⟩
  change x.On s at hxs
  exact ⟨hx.herm, (hxs.add hxs.adj).smul _⟩

lemma Graded.mem_closure_coeff {A : HMat ι} {c : ι → Color}
    (hA : A.Graded Color.tintCoeff c) (hs : A.On s) :
    A ∈ closure {x : HMat ι | x.Graded Color.coeff c ∧ x.On s} :=
  hA.mem_closure (fun k => (Color.closure_coeff k).ge) hs

variable {s : Finset ℕ}

lemma Tint.mem_closure_allowed {A : HMat ℕ} (hA : A.Tint) (hs : A.On s) :
    A ∈ closure {x : HMat ℕ | x.Allowed ∧ x.On s} :=
  hA.mem_closure_coeff hs

lemma Tint.mem_closure_width {A : HMat ℕ} (hA : A.Tint) (hs : A.On s) :
    A ∈ closure {x : HMat ℕ | x.Width s} :=
  closure_mono (by rintro x ⟨h,k⟩; exact ⟨h,k⟩) (hA.mem_closure_allowed hs)

end HMat
end OAI.NumberTheory.BSD.RADCOM
