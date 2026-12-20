/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TArr

/-!
# Changing torsion links

`x.Same y` says the identity passes as an arrow from x to y;
thus sources agree ae, targets agree and arrows and cuts
pass at x iff at y. It needn't mean the presentations are the same!
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink
open Sheet.Arr
variable [L.FractionLaws]
variable {x y z w : L.TLink} {a b : L.BLink}
variable {f : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

/-- Comparison for links with ae-equal sources. -/
def cmp (x y : L.TLink) : V.C.Arr :=
  x.arr y (fun i => (x.src i).id)

/-- Same link, up to presentation and ae changes. -/
structure Same (x y : L.TLink) : Prop where
  id : x.Arr y (fun i => (x.src i).id) x.tgt.id

theorem Same.src (h : x.Same y) : ∀ᶠ i in U, x.src i = y.src i :=
  h.id.host.mono fun _ hi => hi.tgt

theorem Same.tgt (h : x.Same y) : x.tgt = y.tgt := h.id.tgt

section
variable [L.ArrowLaws] (h : ∀ᶠ i in U, x.src i = y.src i)
include h

theorem arr_cmp : x.Arr y (fun i => (x.src i).id) (x.cmp y) :=
  x.arr_self y (h.mono fun _ hi => ⟨rfl,hi⟩)

variable [L.CutLaws]

end

variable [L.CutLaws]

theorem Same.cmp (h : x.Same y) : x.cmp y = x.tgt.id := h.id.eq

theorem Same.refl (x : L.TLink) : x.Same x := ⟨Arr.id x⟩

/-- Changing presentation data up to ae equality. -/
theorem Same.of_pres (num : x.num.Same y.num)
    (p : ∀ᶠ i in U, x.p i = y.p i) (q : x.q = y.q) :
    x.Same y := by
  have k := (BLink.Arr.id x.num).same (.refl _) num
  have tx := x.q_on
  have ty := y.q_on
  rw [← q] at ty
  refine ⟨Arr.square k ?_ ⟨rfl, tx.tgt.symm.trans ty.tgt⟩ ?_⟩
  · filter_upwards [x.p_on,y.p_on,p] with i hx hy hi
    rw [← hi] at hy ⊢
    exact ⟨⟨rfl, hx.tgt.symm.trans hy.tgt⟩, by rw [id_comp hx.tgt, comp_id hx.src]⟩
  · rw [← q, id_comp tx.tgt, comp_id tx.src]

variable [L.ArrowLaws]

namespace Same

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z := by
  have t := k.id.comp h.id
  rw [← h.tgt] at t
  rw [id_comp (show x.tgt.id.tgt = x.tgt from rfl)] at t
  exact ⟨t.congr (h.src.mono fun _ hi => by simp [hi])⟩

theorem symm (h : x.Same y) : y.Same x := by
  constructor
  refine h.id.of_epi (Ob.iso_id _).epi (h.src.mono fun _ hi => ⟨rfl, hi.symm⟩)
    ⟨rfl, h.tgt.symm⟩ ?_
  rw [← h.tgt, id_comp (show x.tgt.id.tgt = x.tgt from rfl)]
  exact (Arr.id x).congr (h.src.mono fun _ hi => by simp [hi])

omit [L.CutLaws]

end Same

theorem Arr.same (h : x.Arr y f f') (s : x.Same z) (t : y.Same w) :
    z.Arr w f f' := by
  have p := t.id.comp (h.comp s.symm.id)
  rw [comp_id (h.src.trans s.tgt), id_comp h.tgt] at p
  exact p.congr ((h.host.and s.src).mono fun _ ⟨hi,si⟩ => by
    rw [comp_id (hi.src.trans si), id_comp hi.tgt])

variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut}

theorem Cut.map_cmp (h : x.Cut A B) (s : ∀ᶠ i in U, x.src i = y.src i) :
    y.Cut A ((x.cmp y).map B) :=
  ((arr_cmp s).map h).congr
    (h.host.mono fun _ hi => by rw [Ob.map_id, inf_eq_left.mpr hi])

theorem Cut.same (h : x.Cut A B) (s : x.Same y) : y.Cut A B := by
  have p := h.map_cmp s.src
  rwa [s.cmp, Ob.map_id, inf_eq_left.mpr h.le] at p

end TLink
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
