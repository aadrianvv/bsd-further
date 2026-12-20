/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Positivity under renaming

Injectivity, entries, Loewner order, quad invariance, positive
definiteness on the whole space and on finite sets of axes.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ γ : Type}
variable {s : Finset ι} {t : Finset κ} {f : ι → κ}
variable {A B : HMat ι}

theorem EntriesIn.ren {S : Type} [SetLike S ℍ] [SubringClass S ℍ] {u : S}
    (h : A.EntriesIn u) (f : ι → κ) :
    (A.ren f).EntriesIn u :=
  QMat.EntriesIn.ren h f f

theorem ren_diagId [DecidableEq κ] (hf : Set.InjOn f s) :
    (diagId s).ren f = diagId (s.image f) :=
  ext (QMat.ren_diagId hf)

theorem On.ren_apply (h : A.On s) (hf : Set.InjOn f s) {i j}
    (hi : i ∈ s) (hj : j ∈ s) :
    A.ren f (f i) (f j) = A i j :=
  QMat.On.ren_apply h hf hi hj

theorem ren_apply (A : HMat ι) (hf : Function.Injective f) (i j) :
    A.ren f (f i) (f j) = A i j :=
  QMat.ren_apply _ hf hf i j

theorem ren_equiv_apply (A : HMat ι) (f : ι ≃ κ) (i j) :
    A.ren f i j = A (f.symm i) (f.symm j) :=
  QMat.ren_equiv_apply _ _ _ i j

theorem On.quad_ren (ha : A.On s) {x : QCol ι} (hx : x.Rows s)
    (hf : Set.InjOn f s) :
    (A.ren f).quad (x.renL f) = A.quad x := by
  rw [ha.ren_eq, pull_quad, hx.selectOn_mul_renL hf]

theorem quad_ren (A : HMat ι) (x : QCol ι) (hf : Function.Injective f) :
    (A.ren f).quad (x.renL f) = A.quad x := by
  obtain ⟨s, ha, hx⟩ := (A.eventually_on.and x.eventually_rows).exists
  exact ha.quad_ren hx hf.injOn

theorem posDef_of_ren (h : (A.ren f).PosDef) (hf : Function.Injective f) :
    A.PosDef := by
  intro x hx
  rw [← quad_ren _ _ hf]
  exact h ((QMat.renL_eq_zero hf).not.mpr hx)

theorem posDef_ren (hf : Function.Bijective f) :
    (A.ren f).PosDef ↔ A.PosDef := by
  refine ⟨fun h => posDef_of_ren h hf.injective, fun h => ?_⟩
  let e := Equiv.ofBijective f hf
  apply posDef_of_ren _ e.symm.injective
  change ((A.ren e).ren _).PosDef
  simpa

theorem PosDef.ren (h : A.PosDef) (hf : Function.Bijective f) :
    (A.ren f).PosDef :=
  (posDef_ren hf).mpr h

section Restr

variable {C : HMat κ}

theorem ren_restr_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, C (f i) (f j) = A i j) :
    (A.restr s).ren (hf.equiv : s ≃ t) = C.restr t := by
  let e : s ≃ t := hf.equiv
  apply ext_apply
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  erw [ren_apply _ e.injective, restr_apply, restr_apply]
  exact (h _ i.prop _ j.prop).symm

theorem posDefOn_iff_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, C (f i) (f j) = A i j) :
    C.PosDefOn t ↔ A.PosDefOn s := by
  rw [← posDef_restr_iff, ← ren_restr_of_bijOn hf h,
    posDef_ren (hf.equiv : s ≃ t).bijective, posDef_restr_iff]

variable [DecidableEq κ]

theorem bijOn_finsetImage (hf : Set.InjOn f s) :
    Set.BijOn f s (s.image f : Finset κ) := by
  rw [Finset.coe_image]
  exact hf.bijOn_image

theorem On.posDefOn_ren_of_subset (ha : A.On s) (hf : Set.InjOn f s)
    {s' : Finset ι} (hs : s' ⊆ s) :
    (A.ren f).PosDefOn (s'.image f) ↔ A.PosDefOn s' :=
  posDefOn_iff_of_bijOn (bijOn_finsetImage (hf.mono hs)) fun _ hi _ hj =>
    ha.ren_apply hf (hs hi) (hs hj)

theorem On.posDefOn_ren (ha : A.On s) (hf : Set.InjOn f s) :
    (A.ren f).PosDefOn (s.image f) ↔ A.PosDefOn s :=
  ha.posDefOn_ren_of_subset hf (Finset.Subset.refl _)

end Restr

theorem On.ren_restr_subtype (ha : A.On s) :
    (A.restr s).ren Subtype.val = A := by
  rw [ren_eq_pull]
  exact ha.restr_pull_pick

theorem On.ren_restr (ha : A.On s) (f : ι → κ) :
    (A.restr s).ren (f ∘ Subtype.val) = A.ren f := by
  rw [← ren_ren, ha.ren_restr_subtype]

theorem On.norm_ren (ha : A.On s) (hf : Set.InjOn f s) :
    ‖A.ren f‖ = ‖A‖ := by
  have hinj : Function.Injective (f ∘ (Subtype.val : s → ι)) :=
    fun i j h => Subtype.ext (hf i.prop j.prop h)
  rw [← ha.ren_restr, ren_eq_pull, norm_pull_eq _ (QMat.select_mul_adj hinj), ha.norm_restr]

theorem norm_ren (A : HMat ι) (hf : Function.Injective f) :
    ‖A.ren f‖ = ‖A‖ := by
  obtain ⟨s, ha⟩ := A.exists_on
  exact ha.norm_ren hf.injOn

/-- Reindexing by an equivalence is isometric for the Frobenius norm. -/
def renEquiv (f : ι ≃ κ) : HMat ι ≃ₗᵢ[ℝ] HMat κ where
  __ := renLinear f
  invFun B := B.ren f.symm
  left_inv A := by
    change (A.ren f).ren _ = _
    simp
  right_inv B := by
    change (B.ren _).ren f = _
    simp
  norm_map' A := norm_ren A f.injective

@[simp] theorem renEquiv_apply (f : ι ≃ κ) (A) :
    renEquiv f A = A.ren f := rfl

@[simp] theorem symm_renEquiv (f : ι ≃ κ) :
    (renEquiv f).symm = renEquiv f.symm :=
  LinearIsometryEquiv.ext fun _ => rfl

end OAI.NumberTheory.BSD.RADCOM.HMat
