/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Consequences of the paired cut theorem

Generator criterion, Boolean implication, and restriction to a subbox
inside the same root lattice.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net.Law
open Set MeasureTheory

universe u v
variable {Λ : Type u} {L : Type v} [Infinite Λ] [Lattice L]
  [IsModularLattice L] [InfSet L] [SupSet L]
  [PairedThm.{u,v}]
  {n : Net Λ L} {B A : Box} {sh : Shape}
  {rank : L → ℝ} {m : ℝ} {p : Pairing Λ}
  (h : n.Law B sh rank m p)
  {s : Finset ℕ} {e f : Event} {t : Test} {w : L}

include h

theorem event_eq_span (hs : s ⊆ p.s) (he : e.Valid B s) :
    n.event B p e = n.span p s (e.Generator B s) := by
  rw [h.paired.generation hs he (U := fun _ => univ) (fun _ _ => infinite_univ)]
  simp

/-- Generator criterion, with pair set as small as the event needs. -/
theorem le_event (hs : s ⊆ p.s) (he : e.Valid B s) (hw : w ≤ n.hi)
    (hg : ∀ r : Grant Λ, e.Generator B s r → w ≤ n.rect p s r) :
    w ≤ n.event B p e := by
  rw [h.event_eq_span hs he]
  exact h.le_span hs (fun _ hr => hr.1) hw hg

theorem event_le_of_implies (he : e.Valid B p.s) (hf : f.Valid B p.s)
    (himp : f.Implies e) :
    n.event B p e ≤ n.event B p f :=
  h.le_event (Finset.Subset.refl _) hf (h.event_mem he).2 fun _ hr =>
    h.event_le_rect (Finset.Subset.refl _) he ⟨hr.1, himp _ hr.2⟩

end OAI.NumberTheory.BSD.RADCOM.Cones.Net.Law
