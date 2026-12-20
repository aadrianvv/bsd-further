/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeParts

/-!
# Geometry of slots

Invariants of slots, independence of sums, and changing test widths.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot

open scoped Classical

variable {k : Kinds} {L L' R R' : Slot k} {s : Shape k}
  {A P : HMat ℕ} {F : Face} {n : ℕ}

theorem Valid.pairing (h : Valid s P F n) : s.Pairing P := by
  induction h with
  | basic hp => exact hp
  | zero => exact .zero
  | add _ _ h g => exact h.add_add g

theorem Valid.dim_le (h : Valid s P F n) : s.dim ≤ n := by
  induction h with
  | basic _ _ le => exact le
  | zero => exact Shape.dim_zero.le
  | add _ _ h g => exact (Shape.dim_add_le ..).trans (Nat.add_le_add h g)

theorem pairing (L : Slot k) : L.shape.Pairing L.pair := L.valid.pairing

theorem dim_le (L : Slot k) : L.shape.dim ≤ L.size := L.valid.dim_le

theorem valid_width (L : Slot k) : L.shape.Valid false L.width :=
  L.shape.valid_self _

theorem nonneg (L : Slot k) : 0 ≤ L.width := L.shape.nonneg

theorem width_eq_iff : L.width = R.width ↔ L.shape = R.shape :=
  Shape.I_injective.eq_iff

theorem independent_add : (L+R).Independent ↔
    L.Independent ∧ R.Independent ∧ L.shape.Apart R.shape := by
  unfold Independent
  rw [shape_add, size_add, Shape.apart_iff]
  have := Shape.dim_add_le L.shape R.shape
  have := L.dim_le
  have := R.dim_le
  omega

namespace Independent

@[simp] theorem zero : (0 : Slot k).Independent := Shape.dim_zero

theorem dim (h : L.Independent) : L.shape.dim = L.size := h

theorem left (h : (L+R).Independent) : L.Independent := (independent_add.mp h).1

theorem right (h : (L+R).Independent) : R.Independent := (independent_add.mp h).2.1

theorem apart (h : (L+R).Independent) : L.shape.Apart R.shape := (independent_add.mp h).2.2

theorem add (h : L.Independent) (g : R.Independent) (ha : L.shape.Apart R.shape) :
    (L+R).Independent := independent_add.mpr ⟨h,g,ha⟩

end Independent

theorem Valid.critical (h : Valid s P F n) (hd : s.dim = n) :
    s.Critical ∅ F s.I := by
  induction h with
  | basic _ hc => exact hc
  | zero => exact Shape.critical_empty.mpr ⟨Shape.point_zero, Face.cost_empty⟩
  | add v w ih ig =>
    let L : Slot k := ⟨_,_,_,_,v⟩
    let R : Slot k := ⟨_,_,_,_,w⟩
    have h : (L+R).Independent := hd
    simpa only [Finset.empty_union] using! h.apart.critical (ih h.left) (ig h.right)

namespace Independent

theorem critical (h : L.Independent) : L.shape.Critical ∅ L.anchor L.width :=
  L.valid.critical h

theorem point (h : L.Independent) : L.shape.Point L.anchor := h.critical.point

theorem node (h : L.Independent) : L.shape.Node L.anchor := h.point.node

theorem cap (h : L.Independent) (A) :
    L.shape.cap L.anchor A = 1 := by
  rw [← h.critical.cap_eq]
  exact L.shape.cap_empty_self

end Independent

/-! ## Same slot -/

namespace Same

@[refl, simp] theorem refl (L : Slot k) : L.Same L := ⟨.refl _, rfl, rfl⟩

@[symm] theorem symm (h : L.Same R) : R.Same L :=
  ⟨h.shape.symm,h.pair.symm,h.size.symm⟩

theorem trans (h : L.Same R) (g : R.Same R') : L.Same R' :=
  ⟨h.shape.trans g.shape,h.pair.trans g.pair,h.size.trans g.size⟩

instance : Trans (Same (k := k)) Same Same := ⟨trans⟩

theorem add (h : L.Same R) (g : L'.Same R') : (L+L').Same (R+R') :=
  ⟨h.shape.add g.shape, by rw [pair_add, pair_add, h.pair, g.pair],
    by rw [size_add, size_add, h.size, g.size]⟩

theorem add_left (h : L.Same R) (L') : (L'+L).Same (L'+R) := (refl _).add h

theorem add_right (h : L.Same R) (R') : (L+R').Same (R+R') := h.add (refl _)

theorem sum {ι : Type*} {L R : ι → Slot k} {I : Finset ι}
    (h : ∀ i ∈ I, (L i).Same (R i)) : (∑ i ∈ I, L i).Same (∑ i ∈ I, R i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem independent (h : L.Same R) : L.Independent ↔ R.Independent := by
  unfold Independent
  rw [h.shape.dim, h.size]

theorem strict (h : L.Same R) : L.width.Strict R.width := h.shape.strict

theorem valid_width (h : L.Same R) : L.shape.Valid false R.width :=
  h.shape.valid.mpr R.valid_width

theorem of_fits (h : L.Independent) (hf : L.shape.Fits R.shape)
    (hp : L.pair = R.pair) (hn : L.size = R.size) : L.Same R :=
  ⟨hf.same (R.dim_le.trans_eq (h.dim.trans hn).symm),hp,hn⟩

theorem relDelta_pos (h : L.Same R) : 0 < L.width.relDelta R.width :=
  h.shape.relDelta_pos

theorem relDelta_add (hL : L.Same L') (hR : R.Same R')
    (hi : (L+R).Independent) :
    (L+R).width.relDelta (L'+R').width =
      L.width.relDelta L'.width * R.width.relDelta R'.width := by
  simpa only [Finset.empty_union, Shape.cap_empty] using!
    hi.apart.cap_union L.shape.face_empty R.shape.face_empty hL.valid_width hR.valid_width

end Same

theorem Independent.congr (h : L.Independent) (g : L.Same R) : R.Independent :=
  g.independent.mp h

/-! ## Constructing slots -/

theorem pick_good (hp : s.Pairing P) (hd : s.dim ≤ n) :
    let L := pick k s.I P n
    L.shape = s ∧ L.pair = P ∧ L.size = n := by
  obtain ⟨F,hf,he⟩ := (s.valid_self false).exists_face s.nonneg
  have hcard : F.card = s.dim := by rw [← hf.rank, he]
  exact pick_spec hp (Shape.critical_empty.mpr ⟨⟨hf,hcard⟩,he⟩) hd

theorem rewidth_spec (h : L.shape.Same s) :
    L.Same (L.rewidth s.I) ∧ (L.rewidth s.I).shape = s := by
  obtain ⟨hs,hp,hn⟩ := pick_good (h.pairing.mp L.pairing) (h.dim.symm.le.trans L.dim_le)
  exact ⟨⟨h.trans (.of_eq hs.symm), hp.symm, hn.symm⟩, hs⟩

theorem rewidth_strict (ha : L.shape.Valid false A) (hp : L.width.Strict A) :
    L.Same (L.rewidth A) ∧ (L.rewidth A).width = A := by
  obtain ⟨s,h,rfl⟩ := ha.exists_same hp
  exact ⟨(rewidth_spec h).1, congrArg Shape.I (rewidth_spec h).2⟩

theorem rewidth_cap (ha : L.shape.Valid false A)
    (hp : 0 < L.shape.cap ∅ A) :
    L.Same (L.rewidth A) ∧ (L.rewidth A).width = A :=
  rewidth_strict ha (ha.cap_empty_pos.mp hp)

theorem exists_change (ha : L.shape.Valid false A)
    (hp : 0 < L.shape.cap ∅ A) :
    ∃ R, L.Same R ∧ R.width = A :=
  ⟨_, rewidth_cap ha hp⟩

@[simp] theorem shape_bare (s : Shape k) : (bare s).shape = s :=
  (pick_good .zero le_rfl).1

@[simp] theorem pair_bare (s : Shape k) : (bare s).pair = 0 :=
  (pick_good .zero le_rfl).2.1

@[simp] theorem size_bare (s : Shape k) : (bare s).size = s.dim :=
  (pick_good .zero le_rfl).2.2

@[simp] theorem independent_bare (s : Shape k) : (bare s).Independent := by
  rw [Independent, shape_bare, size_bare]

theorem independent_add_bare (hi : L.Independent) (ha : L.shape.Apart s) :
    (L + bare s).Independent :=
  hi.add (independent_bare _) (by rw [shape_bare]; exact ha)

namespace Independent

variable {ι : Type*} {I J : Finset ι} {a : ι → Slot k}

theorem subset (hi : (∑ i ∈ I, a i).Independent) (h : J ⊆ I) :
    (∑ i ∈ J, a i).Independent := by
  rw [← Finset.sum_sdiff h] at hi
  exact hi.right

theorem of_mem (hi : (∑ i ∈ I, a i).Independent) {i} (h : i ∈ I) :
    (a i).Independent := by
  simpa only [Finset.sum_singleton] using hi.subset (Finset.singleton_subset_iff.mpr h)

end Independent

end OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot
