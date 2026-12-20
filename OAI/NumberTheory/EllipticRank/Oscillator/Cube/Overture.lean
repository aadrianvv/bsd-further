/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Score
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Register

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

abbrev Tune (E : EC.Env) := ℕˢ ⟶ᵢ SongChip E

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {d n : ℕˢ}

/-- Play a final beat. -/
@[internal] def finale (s : Score E) (n d : ℕˢ) (t : Tune E) : Score E :=
  ★[l := opack (lo d)](fun i => if i = n then (fun j => t (l j)) else s i)

@[internal] def tagSheet (s : Score E) (n d : ℕˢ) (t : Tune E) : Sheet E :=
  sheet (finale s n d t) (n+1)

variable (h : Horn E V) [Oven V]

theorem run_finale (s : Score E) (b : n < breaths) (a : d ≤ full) (t : Tune E) :
    h.run (finale s n d t) (n+1) =
      update d (fun j => h.chip (t j)) (h.run s n) := by
  have e : h.run (finale s n d t) n = h.run s n := by
    apply h.run_congr _ _ b.le; intro i hi j _
    congr 1; standardize with hi; simp [hi.ne]
  rw [(h.runs _).2 n b,e]
  simp_rw [show ∀ j, finale s n d t n j = t (lo d j) by standardize; simp]
  exact bake_pad le_rfl a (f:=fun j => h.run s n + h.chip (t j)) (by legal)

theorem bake_stamp (s : Score E) (b : n < breaths) (a : d ≤ full) (t : Tune E)
    (f : ℕˢ → V.Pt) (lf : Legal f)
    (value : ∀ j < 2^d, h.chip (t j) = f j) :
    h.coat (tagSheet s n d t) = update d f (h.run s n) :=
  (run_finale h s b a t).trans (update_congr (by legal) lf value _)
