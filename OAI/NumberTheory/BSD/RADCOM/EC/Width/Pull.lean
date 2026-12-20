/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename

/-!
# Width pull of sections

The pull arithmetic follows directly from rigidified pull for
general lines and the Pic formulas. We use `ProperConnected` in
places for coherences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable {ι κ μ : Type}

theorem width_nsmul_pull (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    (n • W).pull B = n • W.pull B :=
  map_nsmul (HMat.pullL B) n W

theorem width_pull_nsmul (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    W.pull (n • B) = (n ^ 2) • W.pull B := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ (n ^ 2)]
  apply HMat.ext
  simp [pow_two, mul_smul]

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {c : ι → Color} {d : κ → Color} {e : μ → Color}
  {W V : HMat ι} {B : QMat ι κ} {C : QMat κ μ}

section

variable (c d)

theorem widthPull_diagId (W : HMat ι) (t : Finset ι) (s : (E.powX A c).Fn) :
    E.widthPull I c c W (QMat.diagId t) s =
      (E.lin I c c (QMat.diagId t)).comap s := by
  rw [widthPull, ← E.pull_width_diagId I c W t, Line.cpull_pull]

end

variable [CubeLaw]

theorem widthPull_mem (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    {s} (hs : s ∈ (E.width I c W).sects) :
    E.widthPull I c d W B s ∈ (E.width I d (W.pull B)).sects :=
  (E.ready_lin I h hb).cpull_mem hs

theorem widthPull_mul [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (k : V.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (s t : (E.powX A c).Fn) :
    E.widthPull I c d (W+V) B (s*t) =
      E.widthPull I c d W B s * E.widthPull I c d V B t := by
  rw [widthPull, E.width_add I k.standard, HMat.add_pull,
      E.width_add I (k.pull hb).standard]
  exact (E.ready_lin I h hb).cpull_mul (E.ready_lin I k hb) s t

theorem widthPull_widthPull [(E.powX A e).ProperConnected]
    (h : W.Doubled I.isSome c)
    (hb : B.Integral I.isSome c d) (hc : C.Integral I.isSome d e)
    (s : (E.powX A c).Fn) :
    E.widthPull I d e (W.pull B) C (E.widthPull I c d W B s) =
      E.widthPull I c e W (B*C) s := by
  unfold widthPull
  rw [(E.ready_lin I h hb).cpull_cpull (E.ready_lin I (h.pull hb) hc)
        (E.lin_additive ..).zero_comp,
      E.lin_mul I hb hc, HMat.pull_mul]

end Curve
end OAI.NumberTheory.BSD.RADCOM
