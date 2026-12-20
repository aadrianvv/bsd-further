/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic

/-!
# API for flattening composed limits

Use `ν.exists_flat l m`, `ν.exists_outer l n` with matching condition
to produce composed generic links; correspondingly `ν.exists_bflat`,
`ν.exists_bouter` for bundle links. Variants `_of` prescribe actual
source, and `_given` for bundles to prescribe generic links.

For the special case of a composed limit where the inner row needn't
have UI, use `ν.exists_bm`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
open Sheet Filter Topology
universe u v w

variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  (z : ∀ i, κ i → Ω)
  (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
  (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
  (L : Limit U X Y) (M : Limit (fubiniOn U V z) W Y)

variable {z W K L M} {ν : Flatten z W K L M}
variable {l l' : ∀ i, (K i).g.UPLink} {m m' : L.g.UPLink} {n n' : M.g.UPLink}
variable {a a' : ∀ i, (K i).BLink} {b b' : L.BLink} {c c' : M.BLink}

namespace Glue

variable (h : ν.Glue l m n)
include h

theorem mid : ∀ᶠ i in U, (l i).tgt = m.src i := ν.glue_mid h

theorem src : ∀ᶠ i in U, ∀ᶠ j in V i, n.src (z i j) = (l i).src j := ν.glue_src h

theorem tgt : n.tgt = m.tgt := ν.glue_tgt h

theorem mul (h' : ν.Glue l' m' n') : ν.Glue (l * l') (m * m') (n * n') :=
  ν.glue_mul h h'

theorem plus (h' : ν.Glue l' m' n') :
    ν.Glue (fun i => (l i).plus (l' i)) (m.plus m') (n.plus n') :=
  ν.glue_plus h h'

theorem cut_iff {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f}
    (hde : ∀ᶠ i in U, (l i).Cut (fun j => d (z i j)) (e i)) :
    n.Cut d f ↔ m.Cut e f :=
  ν.glue_cut h hde

theorem arr_iff (h' : ν.Glue l' m' n')
    {d : ∀ ω, (W ω).G.Arr} {e : ∀ i, (X i).G.Arr} {f}
    (hde : ∀ᶠ i in U, (l i).Arr (l' i) (fun j => d (z i j)) (e i)) :
    n.Arr n' d f ↔ m.Arr m' e f :=
  ν.glue_arr h h' hde

theorem pass_iff {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C}
    (hab : ∀ᶠ i in U, (K i).Pass (fun j => A (z i j)) (l i) (B i)) :
    M.Pass A n C ↔ L.Pass B m C :=
  ν.glue_pass h hab

end Glue

section
variable (ν l m n)

theorem exists_flat (hm : ∀ᶠ i in U, (l i).tgt = m.src i) :
    ∃ n, ν.Glue l m n := by
  obtain ⟨A,hA⟩ := ν.inj.extend (X := fun ω => (W ω).G.Ob) (fun i => (l i).src)
  obtain ⟨n,h,-⟩ := ν.exists_flat_of l m hm (A := A)
    (.of_forall fun i => .of_forall (hA i))
  exact ⟨n,h⟩

end

namespace BMGlue

variable (h : ν.BMGlue l b c)
include h

theorem tgt : c.tgt = b.tgt := ν.bm_tgt h

variable {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f : Y.G.Cut} {t : ℝ}

end BMGlue

namespace BGlue

variable (h : ν.BGlue a b c)
include h

theorem pass :
    ∀ᶠ i in U, (K i).Pass (fun j => c.src (z i j)) (a i).g (b.src i) := by
  filter_upwards [h.mid,h.src] with i hm hs
  rw [← hm]
  exact (a i).pass.congr (hs.mono fun _ e => e.symm)

theorem bm : ν.BMGlue (fun i => (a i).g) b c :=
  ν.bm_of_ui h.glue h.pass

theorem tgt : c.tgt = b.tgt := h.bm.tgt

variable {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f : Y.G.Cut}

end BGlue

variable (ν)

section BundleExistence

variable (a b c)

/-- Compose inner bundle links and an outer bundle link.
Variant prescribing both the flat generic link and flat bundle source. -/
theorem exists_bflat_given_of
    (h : ν.Glue (fun i => (a i).g) b.g n)
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i)
    {A : ∀ ω, (W ω).C.Ob}
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, A (z i j) = (a i).src j) :
    ∃ c, ν.BGlue a b c ∧ c.g = n ∧ c.src = A := by
  have hp : M.Pass A n b.tgt := by
    refine (h.pass_iff ?_).mpr b.pass
    filter_upwards [hs,hm] with i hi him
    rw [← him]
    exact (a i).pass.congr (hi.mono fun _ e => e.symm)
  exact ⟨⟨_,_,_,hp⟩,⟨h,hm,hs⟩,rfl,rfl⟩

theorem exists_bflat_of
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i)
    {A : ∀ ω, (W ω).C.Ob}
    (hs : ∀ᶠ i in U, ∀ᶠ j in V i, A (z i j) = (a i).src j) :
    ∃ c, ν.BGlue a b c ∧ c.src = A := by
  have hm' : ∀ᶠ i in U, (a i).g.tgt = b.g.src i := by
    filter_upwards [hm,b.eta_src] with i hi he
    rw [← (a i).eta_tgt, hi, he]
  obtain ⟨_,h⟩ := ν.exists_flat _ _ hm'
  obtain ⟨c,g,-,e⟩ := ν.exists_bflat_given_of a b h hm hs
  exact ⟨c,g,e⟩

theorem exists_bflat
    (hm : ∀ᶠ i in U, (a i).tgt = b.src i) :
    ∃ c, ν.BGlue a b c := by
  obtain ⟨A,hA⟩ := ν.inj.extend (X := fun ω => (W ω).C.Ob) (fun i => (a i).src)
  obtain ⟨c,g,-⟩ := ν.exists_bflat_of a b hm (A := A)
    (.of_forall fun i => .of_forall (hA i))
  exact ⟨c,g⟩

end BundleExistence

section Lines

variable {p : ∀ ω, (W ω).Place} {q : ∀ i, (X i).Place} {r : Y.Place}

include ν in
theorem lines_iff_ae
    (h : ∀ᶠ i in U, (K i).Lines (fun j => p (z i j)) (q i)) :
    M.Lines p r ↔ L.Lines q r := by
  constructor
  · intro hp
    constructor
    · filter_upwards [h,fubiniOn.eventually.mp hp.weight] with i hi hi'
      obtain ⟨j,hq,hr⟩ := (hi.weight.and hi').exists
      exact hq.symm.trans hr
    · intro t
      refine (ν.glue_one.pass_iff ?_).mp (hp.pass t)
      exact h.mono fun _ hi => hi.pass t
  · intro hq
    constructor
    · rw [fubiniOn.eventually]
      filter_upwards [h,hq.weight] with i hi hi'
      exact hi.weight.mono fun _ hj => hj.trans hi'
    · intro t
      refine (ν.glue_one.pass_iff ?_).mpr (hq.pass t)
      exact h.mono fun _ hi => hi.pass t

include ν in
theorem lines_iff
    (h : ∀ i, (K i).Lines (fun j => p (z i j)) (q i)) :
    M.Lines p r ↔ L.Lines q r :=
  ν.lines_iff_ae (.of_forall h)

end Lines

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
