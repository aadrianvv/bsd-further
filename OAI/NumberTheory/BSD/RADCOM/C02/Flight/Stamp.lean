/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Push

/-!
# Operations on marked Flights

Correspond by finite trimming (`.gene`, `.quote`) to the finite operations
on marked generators in Stamp.Card.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM

namespace Flight

variable {S S' K R A : Type} [Field K]

/-- Like `Gen.contract`, but without site move. -/
abbrev fuse [Fintype R] (x : Flight S (R → K)) (y : Flight S (R × A → K)) :
    Flight S (A → K) :=
  x.join y (fun u v a => ∑ r, u r * v (r, a))

end Flight

open Layout

namespace Stamp.Decor

variable {τ S S' K : Type} (D : Stamp.Decor τ) {L M : Layout τ}

abbrev Air (S K : Type) (L : Layout τ) := Flight S (D.Let L → K)

/-- Layout of the legs in D at specified sites. -/
abbrev airLoc (sites : τ → S) (L : Layout τ) :
    OAI.NumberTheory.Transcendence.Tensor.Layout S (D.Let L) :=
  .pi fun i => .atom (sites (L.tag i)) _

/-- Layout as a flight (zero scores, returning index). -/
abbrev airLegs (sites : τ → S) (L : Layout τ) : Flight S (D.Let L) :=
  Flight.finite (D.airLoc sites L) (fun _ => 0) (.const ..) id

/-- Interpret layout legs as ordinary, at specified sites. -/
abbrev airOpen (sites : τ → S) (g : D.Air S K L) : Flight S K :=
  (D.airLegs sites L).join g (fun a x => x a)

variable [Field K]

abbrev airProd (g : D.Air S K L) (h : D.Air S K M) : D.Air S K (L ++ₗ M) :=
  (g.tensor h).rows (pack L M D.alpha).symm

def airList (o : S) {E : Type*} (leg : E → Layout τ) (g : ∀ e, D.Air S K (leg e)) :
    (l : List E) → D.Air S K (Layout.fold leg l)
  | [] => Flight.wire K (D.Let empty) o
  | e :: l => D.airProd (g e) (airList o leg g l)

/-- Mark at specified sites. -/
abbrev airMarkAt (o b : S) (g : D.Air S K L) : D.Air S K L :=
  let tag : S → Flight S (Hom L L) := fun p => .atom p (fun _ => 0) id
  g.join ((tag o).join (tag b) Prod.mk)
    (fun x e a => if e.1 = e.2 then x ((e.1.relabel D.alpha).symm a) else 0)

abbrev airMark (a : ℝ) (g : D.Air Plane K L) : D.Air Plane K L :=
  D.airMarkAt 0 (D.spot a) g

lemma gene_airMark (a : ℝ) (g : D.Air Plane K L) (k : ℕ) :
    (D.airMark a g).gene k = D.mark a (g.gene k) := rfl

lemma quote_airOpen (g : D.Air Plane K L) {C : Tariff K} (P : Price Site C) (k : ℕ) :
    (D.airOpen D.site g).quote P k = D.quote P (g.gene k) := by
  unfold Flight.quote quote
  exact congrArg (fun w => P.score (((D.view L).prod (g.gene k).view).map (cloud 1)) w
    (g.gene k).tensor) (funext (fun x => zero_add _))

variable (f : S → S') (d : ℝ)

lemma push_airLegs (sites : τ → S) (L : Layout τ) :
    (D.airLegs sites L).push f d = D.airLegs (f ∘ sites) L := by
  apply Flight.extmk
  · change (D.airLoc sites L).map f = D.airLoc (f ∘ sites) L
    simp only [airLoc, OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi, OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom]
    rfl
  · exact fun _ => mul_zero _
  · intro; rfl

omit [Field K] in
lemma push_airOpen (sites : τ → S) (g : D.Air S K L) :
    (D.airOpen sites g).push f d = D.airOpen (f ∘ sites) (g.push f d) := by
  rw [airOpen, airOpen, Flight.push_join, push_airLegs]

lemma push_airMarkAt (o b : S) (g : D.Air S K L) :
    (D.airMarkAt o b g).push f d = D.airMarkAt (f o) (f b) (g.push f d) := by
  simp only [airMarkAt, Flight.push_join, Flight.push_atom, mul_zero]

end Stamp.Decor
end OAI.NumberTheory.BSD.RADCOM
