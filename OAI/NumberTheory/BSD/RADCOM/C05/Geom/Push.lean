/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Push
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology

/-!
# Push on canonical flags

Aliases for `OAI.NumberTheory.ShaFiniteness.Flags.Push`, avoiding `Obj` elaboration issues.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped unitInterval ENNReal
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {c d : ℝ}

namespace Push
variable (p : Push c f)
include p

lemma cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  p.cut_push (X := F L) (Y := F M) x t

lemma pushF_mono : Monotone (pushF f) :=
  p.push_mono (X := F L) (Y := F M)

lemma pushF_zero : pushF f 0 = 0 :=
  p.push_zero (X := F L) (Y := F M)

lemma pushF_shift (x : F L) (s : ℝ) : pushF f (shift x s) = shift (pushF f x) s :=
  p.push_shift (X := F L) (Y := F M) x s

lemma pushF_anchor (s : ℝ) : pushF f (anchor s) = anchor s :=
  p.push_anchor (X := F L) (Y := F M) s

lemma pushF_indic (U : L) : pushF f (indic U) = indic (f U) :=
  p.push_ind (X := F L) (Y := F M) U

lemma pushF_dil (s : ℝ) (x : F L) : pushF f (dil s x) = dil s (pushF f x) :=
  p.push_dil (X := F L) (Y := F M) s x

lemma d1_pushF_le (x y : F L) : d1 (pushF f x) (pushF f y) ≤ c * d1 x y :=
  p.d1_push_le (X := F L) (Y := F M) x y

lemma dist_pushF_sq_le (x y : F L) : dist (pushF f x) (pushF f y) ^ 2 ≤ c * dist x y ^ 2 :=
  p.dist_push_sq_le (X := F L) (Y := F M) x y

lemma lipschitz_pushF : LipschitzWith (Real.sqrt c).toNNReal (pushF f) :=
  p.lipschitz_push (X := F L) (Y := F M)

lemma continuous_pushF : Continuous (pushF f) :=
  p.continuous_push (X := F L) (Y := F M)

end Push

namespace Grade
variable (p : Grade c f)
include p

lemma len_pushF (x : F L) : len (pushF f x) = c * len x :=
  p.len_push (X := F L) (Y := F M) x

lemma size_pushF_sq (x : F L) : size (pushF f x) ^ 2 = c * size x ^ 2 :=
  p.size_push_sq (X := F L) (Y := F M) x

lemma le_pair_pushF (x y : F L) :
    c * pair x y ≤ pair (pushF f x) (pushF f y) :=
  p.le_pair_push (X := F L) (Y := F M) x y

end Grade

namespace Embed
variable (p : Embed c f)
include p

lemma gap_pushF (x y : F L) :
    gap (pushF f x) (pushF f y) = c * gap x y :=
  p.gap_push (X := F L) (Y := F M) x y

lemma displ_pushF (x y : F L) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push (X := F L) (Y := F M) x y

lemma dist_pushF_sq (x y : F L) :
    dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2 :=
  p.dist_push_sq (X := F L) (Y := F M) x y

lemma pair_pushF (x y : F L) :
    pair (pushF f x) (pushF f y) = c * pair x y :=
  p.pair_push (X := F L) (Y := F M) x y

lemma pushF_chord (x y : F L) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) x y t

lemma pushF_cadd (x y : F L) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) x y

lemma pushF_inf (x y : F L) :
    pushF f (x ⊓ y) = pushF f x ⊓ pushF f y :=
  p.push_inf (X := F L) (Y := F M) x y

lemma pushF_sup (x y : F L) :
    pushF f (x ⊔ y) = pushF f x ⊔ pushF f y :=
  p.push_sup (X := F L) (Y := F M) x y

end Embed

namespace RIso
variable (e : RIso L M)

lemma isometry_pushF : Isometry (pushF e) :=
  e.isometry_push (X := F L) (Y := F M)

end RIso

lemma Simple.pushF {x : F L} (hx : Simple x) (p : Push c f) : Simple (pushF f x) :=
  hx.push p

lemma Levels.Supports.pushF {g : Levels} {x : F L}
    (hx : g.Supports x) (p : Push c f) : g.Supports (pushF f x) :=
  hx.push p

lemma Push.pushF_round (p : Push c f) (g : Levels) (x : F L) :
    pushF f (g.round x) = g.round (pushF f x) :=
  p.push_round (Y := F M) g x

variable {X : Type*} [Flags X]

/-- Canonical copy of a raw flag. -/
def canonical (x : X) : F (Obj X) := push (X := X) id x

theorem cut_canonical (x : X) (t : ℝ) : cut (canonical x) t = cut x t :=
  Push.id.cut_push (X := X) (Y := F (Obj X)) x t

def canonicalEquiv (X : Type*) [Flags X] : X ≃o F (Obj X) where
  toFun := canonical
  invFun := push id
  left_inv := fun x => cut_ext fun t =>
    (Push.id.cut_push (X := F (Obj X)) (Y := X) (canonical x) t).trans (cut_canonical x t)
  right_inv := fun y => cut_ext fun t =>
    (cut_canonical (push (X := F (Obj X)) id y : X) t).trans
      (Push.id.cut_push (X := F (Obj X)) (Y := X) y t)
  map_rel_iff' := fun {x y} => by
    change canonical x ≤ canonical y ↔ _
    rw [le_iff_cut, le_iff_cut]
    simp only [cut_canonical]

theorem canonical_surjective : Function.Surjective (canonical (X := X)) :=
  (canonicalEquiv X).surjective

theorem isometry_canonical : Isometry (canonical (X := X)) :=
  RIso.isometry_push (X := X) (Y := F (Obj X)) (RIso.refl _)

theorem canonical_le_canonical {x y : X} : canonical x ≤ canonical y ↔ x ≤ y :=
  (canonicalEquiv X).le_iff_le

theorem canonical_zero :
    canonical (0 : X) = 0 :=
  Push.id.push_zero (X := X) (Y := F (Obj X))

theorem canonical_anchor (s : ℝ) :
    canonical (anchor s : X) = anchor s :=
  Push.id.push_anchor (X := X) (Y := F (Obj X)) s

theorem canonical_shift (x : X) (s : ℝ) :
    canonical (shift x s) = shift (canonical x) s :=
  Push.id.push_shift (X := X) (Y := F (Obj X)) x s

theorem canonical_dil (s : ℝ) (x : X) :
    canonical (dil s x) = dil s (canonical x) :=
  Push.id.push_dil (X := X) (Y := F (Obj X)) s x

theorem canonical_ind (U : Obj X) :
    canonical (ind U : X) = indic U :=
  Push.id.push_ind (X := X) (Y := F (Obj X)) U

theorem canonical_inf (x y : X) :
    canonical (x ⊓ y) = canonical x ⊓ canonical y :=
  Embed.id.push_inf (X := X) (Y := F (Obj X)) x y

theorem canonical_sup (x y : X) :
    canonical (x ⊔ y) = canonical x ⊔ canonical y :=
  Embed.id.push_sup (X := X) (Y := F (Obj X)) x y

theorem canonical_cadd (x y : X) :
    canonical (cadd x y) = cadd (canonical x) (canonical y) :=
  Embed.id.push_cadd (X := X) (Y := F (Obj X)) x y

theorem gap_canonical (x y : X) :
    gap (canonical x) (canonical y) = gap x y :=
  (Embed.id.gap_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem pair_canonical (x y : X) :
    pair (canonical x) (canonical y) = pair x y :=
  (Embed.id.pair_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem len_canonical (x : X) :
    len (canonical x) = len x :=
  (Embed.id.toGrade.len_push (X := X) (Y := F (Obj X)) x).trans (one_mul _)

end OAI.NumberTheory.ShaFiniteness
