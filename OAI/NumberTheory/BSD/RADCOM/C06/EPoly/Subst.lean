/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Substitution in width polynomials

* `Poly.pull P` evaluates at `W.pull P`.
* `DiffOp.via P` transports operator, e.g. row x to xP.
* Tinted substitution preserves pins and shells.
* `Poly.op_eq_on`: evaluation agreement on supported widths propagates
  to differential operators supported there.
* `Poly.split_on` etc: differentiate split identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable {s t : Finset ℕ}

namespace DiffOp

variable (P R : QMat ℕ ℕ)

/-- Operator substitution: transport direction W to `W.pull P`,
and square/bracket row x to xP. -/
def via : DiffOp (HMat ℕ) →ₐ[ℝ] DiffOp (HMat ℕ) := push (HMat.pullL P)

@[simp] lemma via_d (W : HMat ℕ) : via P (d W) = d (W.pull P) := push_d ..

@[simp] lemma via_ux (x : QRow ℕ) : via P (ux x) = ux (x * P) := by
  rw [ux, ux, via_d, QMat.sq_mul]

@[simp] lemma via_bra (x y : QRow ℕ) : via P (bra x y) = bra (x*P) (y*P) := by
  simp [bra, QMat.sub_mul]

variable {A : DiffOp (HMat ℕ)}

lemma On.via_diagId (h : A.On s) : via (.diagId s) A = A :=
  h fun _ hw => hw.pull_diagId

lemma On.push_eq (ha : A.On s)
    {f g : HMat ℕ →L[ℝ] HMat ℕ} (h : ∀ W, W.On s → f W = g W) :
    push f A = push g A := by
  rw [← ha.via_diagId, via, ← push_comp, ← push_comp]
  congr 2
  exact ContinuousLinearMap.ext fun W => h _ (W.on_pull_diagId s)

lemma On.push (ha : A.On s)
    {f : HMat ℕ →L[ℝ] HMat ℕ} (h : ∀ W, W.On s → (f W).On t) :
    (push f A).On t := by
  intro g hg
  rw [← push_comp]
  exact ha.push_eq fun W hw => hg _ (h _ hw)

end DiffOp

namespace Poly

variable (P R : QMat ℕ ℕ)

/-- Polynomial substitution. -/
def pull : Poly (HMat ℕ) →ₐ[ℝ] Poly (HMat ℕ) := comp (HMat.pullL P)

@[simp] lemma pull_apply (p : Poly (HMat ℕ)) (W : HMat ℕ) :
    pull P p W = p (W.pull P) := comp_apply ..

lemma smul_pull (p : Poly (HMat ℕ)) (A : DiffOp (HMat ℕ)) :
    A • pull P p = pull P (DiffOp.via P A • p) := smul_comp ..

variable {p q : Poly (HMat ℕ)} {A B : DiffOp (HMat ℕ)}
variable {W U : HMat ℕ}

/-- Equality on s propagates to supported operations. -/
lemma op_eq_on (h : ∀ W, W.On s → p W = q W) (ha : A.On s) (hw : W.On s) :
    (A • p) W = (A • q) W := by
  have hh : pull (.diagId s) p = pull (.diagId s) q := by
    ext
    rw [pull_apply, pull_apply]
    exact h _ (HMat.on_pull_diagId ..)
  rw [← hw.pull_diagId, ← pull_apply, ← pull_apply, ← ha.via_diagId,
    ← smul_pull, ← smul_pull, hh]

lemma op_eq_pull_on (b : HMat ℕ) (h : ∀ W, W.On s → p W = q (W.pull P + b))
    (ha : A.On s) (hw : W.On s) :
    (A • p) W = (DiffOp.via P A • q) (W.pull P + b) := by
  simpa [smul_pull, smul_shift] using
    op_eq_on (p := p) (q := pull P (shift b q)) (by simpa) ha hw

variable {ι : Type*}

/-- Differentiate a split identity (finite sum version). -/
lemma split_sum_on (I : Finset ι) (l r : ι → Poly (HMat ℕ))
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = ∑ i ∈ I, l i W * r i U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A*B) • p) (W+U) = ∑ i ∈ I, (A • l i) W * (B • r i) U := by
  have k := split_sum (p := p)
    (HMat.pullL (.diagId s)) (HMat.pullL (.diagId t)) 0 I
    (fun i => pull (.diagId s) (l i)) (fun i => pull (.diagId t) (r i))
    (by
      intro W U
      simp only [HMat.pullL_apply, zero_add, pull_apply]
      exact h _ _ (W.on_pull_diagId s) (U.on_pull_diagId t)) A B W U
  rw [← DiffOp.via, ← DiffOp.via] at k
  simpa only [smul_pull, ha.via_diagId, hb.via_diagId,
    HMat.pullL_apply, pull_apply, hw.pull_diagId, hu.pull_diagId, zero_add] using k

/-- Differentiate a split identity. -/
lemma split_on {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = l W * r U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A*B) • p) (W+U) = (A • l) W * (B • r) U := by
  simpa using split_sum_on (p := p) {()} (fun _ => l) (fun _ => r) (by simpa) ha hb hw hu

lemma split_left {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = l W * r U)
    (ha : A.On s) (hw : W.On s) (hu : U.On t) :
    (A • p) (W+U) = (A • l) W * r U := by
  simpa using split_on h ha .one hw hu

variable {P : QMat ℕ ℕ}

open scoped RealInnerProductSpace

lemma Pins.comp (h : p.Pins s) (L : HMat ℕ →L[ℝ] HMat ℕ)
    (hL : ∀ X : HMat ℕ, X.Tint → X.On s → ∃ Y : HMat ℕ, Y.Tint ∧ Y.On t ∧
      ∀ W, ⟪L W, X⟫ = ⟪W, Y⟫) :
    (comp L p).Pins t := by
  constructor
  intro W V he
  rw [comp_apply, comp_apply]
  apply h.same
  intro X hx hon
  obtain ⟨Y, hy, hon', he'⟩ := hL X hx hon
  rw [he', he', he Y hy hon']

lemma Pins.pull (h : p.Pins s) (hc : P.Tint) (hr : P.Rows t) :
    (pull P p).Pins t :=
  h.comp (HMat.pullL P) fun X hx _ =>
    ⟨X.push P, hx.push hc, X.on_push hr, fun W => W.inner_pull ..⟩

lemma Pins.apply_clip (h : p.Pins s) (W : HMat ℕ) :
    p (W.pull (.diagId s)) = p W :=
  h.same fun X _ hx => by
    rw [HMat.inner_pull, ← HMat.pull_adj, QMat.adj_diagId, hx.pull_diagId]

lemma Pins.pull_diagId (h : p.Pins s) : Poly.pull (.diagId s) p = p := by
  ext
  rw [pull_apply, h.apply_clip]

lemma Pins.ext_on (hp : p.Pins s) (hq : q.Pins s)
    (h : ∀ W, W.On s → p W = q W) : p = q := by
  ext W
  rw [← hp.apply_clip W, ← hq.apply_clip W]
  exact h _ (W.on_pull_diagId s)

variable {I : Finset ι} {f : ι → Poly (HMat ℕ)}

lemma Pins.sum (h : ∀ i ∈ I, (f i).Pins s) : (∑ i ∈ I, f i).Pins s := by
  constructor
  intro W V he
  rw [sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i hi => (h i hi).same he

lemma Shell.sum (h : ∀ i ∈ I, (f i).Shell s) : (∑ i ∈ I, f i).Shell s :=
  (subspace s).sum_mem h

lemma Sunny.sum (h : ∀ i ∈ I, (f i).Sunny W) : (∑ i ∈ I, f i).Sunny W :=
  fun _ he => by rw [sum_apply]; exact Finset.sum_nonneg fun i hi => h i hi he

lemma Shell.algebraMap (x : ℝ) : (algebraMap _ _ x : Poly (HMat ℕ)).Shell s := by
  simpa only [Algebra.smul_def, mul_one] using (Shell.one (s := s)).smul x

lemma Pins.algebraMap (x : ℝ) : (algebraMap _ _ x : Poly (HMat ℕ)).Pins s :=
  (Shell.algebraMap x).pins

end Poly
end OAI.NumberTheory.BSD.RADCOM.Eul
