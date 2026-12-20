/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Tactic
public import Mathlib.Order.ModularLattice

/-! # Lattice conveniences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

section Lattice
variable {ι : Sort*} {A : ι → Span F}

namespace Span

lemma mem_add_iff : x ∈ M + N ↔ ∃ y ∈ M, x - y ∈ N := by
  constructor
  · rintro h
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp h
    exact ⟨y, hy, by silk⟩
  · rintro ⟨y, _, _⟩
    silk

instance : IsModularLattice (Span F) := by
  refine ⟨fun {M} N {J} h x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := mem_add_iff.mp (mem_inf.mp hx).1
  silk

/-- Modular law in `+` notation. -/
lemma modular (h : M ≤ J) (N : Span F) : (M + N) ⊓ J = M + (N ⊓ J) :=
  sup_inf_assoc_of_le N h

/-- A useful form to hint to `silk`. -/
lemma slide (J : Span F) (h : L ≤ M + N) (hL : L ≤ J) (hM : M ≤ J) :
    L ≤ M + (N ⊓ J) := by
  silk [modular hM N]

lemma mem_iSup (i : ι) (h : x ∈ A i) : x ∈ ⨆ i, A i := le_iSup A i h

lemma directed_mem_iSup [Nonempty ι] (h : Directed (· ≤ ·) A) :
    x ∈ ⨆ i, A i ↔ ∃ i, x ∈ A i := by
  refine ⟨fun hx => ?_, fun ⟨i, g⟩ => mem_iSup i g⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  let C := ofPred (fun y => ∃ j, y ∈ A j) ⟨i, zero_mem _⟩ (by
    rintro a b ⟨j, _⟩ ⟨k, _⟩
    obtain ⟨l, _, _⟩ := h j k
    exact ⟨l, by silk⟩)
  have u : (⨆ i, A i) ≤ C :=
    iSup_le fun j _ g => mem_ofPred.mpr ⟨j, g⟩
  have := mem_ofPred.mp (u hx)
  exact this

lemma iSup_mul (A : ι → Span F) (M : Span F) :
    (⨆ i, A i) * M = ⨆ i, A i * M := by
  refine eq_of_forall_ge_iff fun J => ?_
  simp only [iSup_le_iff, ← le_div]

lemma mul_iSup (M : Span F) (A : ι → Span F) :
    M * (⨆ i, A i) = ⨆ i, M * A i := by
  simpa only [mul_comm] using iSup_mul A M

end Span

lemma Over.iSup (h : ∀ i, Over R (A i)) : Over R (⨆ i, A i) := by
  rw [Over, Span.mul_iSup]
  exact iSup_mono h

end Lattice

section Hull
variable {s t : Set F}

lemma hull_empty : hull (∅ : Set F) = 0 :=
  le_bot_iff.mp (hull_le.mpr fun _ h => h.elim)

lemma hull_singleton (x : F) : hull {x} = ⌜x⌝ :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

lemma hull_union (s t : Set F) : hull (s ∪ t) = hull s + hull t :=
  eq_of_forall_ge_iff fun _ =>
    hull_le.trans ((Set.union_subset_iff).trans
      ((and_congr hull_le.symm hull_le.symm).trans sup_le_iff.symm))

lemma hull_insert (x : F) (s : Set F) : hull (insert x s) = ⌜x⌝ + hull s := by
  rw [← Set.singleton_union, hull_union, hull_singleton]

lemma hull_mono (h : s ⊆ t) : hull s ≤ hull t :=
  hull_le.mpr fun _ hx => mem_hull (h hx)

lemma range_mem_hull {ι : Sort*} (f : ι → F) (i : ι) :
    f i ∈ hull (Set.range f) := mem_hull ⟨i, rfl⟩

lemma hull_mul_le : hull s * M ≤ N ↔ ∀ ⦃x y⦄, x ∈ s → y ∈ M → x * y ∈ N := by
  rw [← Span.le_div, hull_le]
  exact ⟨fun h _ _ a b => Span.mem_div.mp (h a) b,
    fun h _ a => Span.mem_div.mpr fun _ => h a⟩

lemma mul_hull_le : M * hull s ≤ N ↔ ∀ ⦃x y⦄, x ∈ M → y ∈ s → x * y ∈ N := by
  rw [mul_comm, hull_mul_le]
  constructor <;> intro h x y a b <;> rw [mul_comm] <;> exact h b a

lemma hull_mul_hull_le :
    hull s * hull t ≤ N ↔ ∀ ⦃x y⦄, x ∈ s → y ∈ t → x * y ∈ N := by
  rw [hull_mul_le]
  refine ⟨fun h _ _ a b => h a (mem_hull b), fun h x y a b => ?_⟩
  have g : hull t ≤ N / ⌜x⌝ := hull_le.mpr fun z c => by silk [h a c]
  silk

lemma Over.hull_le (h : Over R M) (g : ∀ ⦃x⦄, x ∈ s → x ∈ M) : R * hull s ≤ M := by
  silk [Silk.hull_le.mpr g]

lemma hull_induction {p : F → Prop} (zero : p 0)
    (sub : ∀ ⦃x y⦄, p x → p y → p (x - y)) (base : ∀ ⦃x⦄, x ∈ s → p x)
    (hx : x ∈ hull s) : p x := by
  have g : hull s ≤ Span.ofPred p zero sub := hull_le.mpr fun _ a =>
    Span.mem_ofPred.mpr (base a)
  exact Span.mem_ofPred.mp (g hx)

/-- Induction on generated module elements, using addition and base terms `r*x`. -/
lemma mul_hull_induction {p : F → Prop} (zero : p 0)
    (add : ∀ ⦃x y⦄, p x → p y → p (x + y))
    (base : ∀ ⦃x y⦄, x ∈ M → y ∈ s → p (x * y))
    (hx : x ∈ M * hull s) : p x := by
  let I := Span.ofPred (fun x => p x ∧ p (-x))
    ⟨zero, by simpa⟩ fun a b h g =>
      ⟨by rw [sub_eq_add_neg]; exact add h.1 g.2,
       by rw [neg_sub, sub_eq_add_neg]; exact add g.1 h.2⟩
  have k : M * hull s ≤ I := mul_hull_le.mpr fun _ _ a b =>
    Span.mem_ofPred.mpr ⟨base a b, by rw [← neg_mul]; exact base (neg_mem a) b⟩
  exact (Span.mem_ofPred.mp (k hx)).1

end Hull

section Sum
variable {ι : Type*} {A : ι → Span F} {f : ι → F} {s : Finset ι}

lemma Box.prod_mem (r : Box R) (h : ∀ i ∈ s, f i ∈ R) : ∏ i ∈ s, f i ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; silk
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact r.mul_mem h.1 (ih h.2)

end Sum

section Pocket

lemma UnitAt.inv (u : UnitAt R x) : UnitAt R x⁻¹ := by
  silk [inv_inv x]

lemma UnitAt.mul (r : Box R) (u : UnitAt R x) (v : UnitAt R y) :
    UnitAt R (x*y) := by
  silk [mul_inv_rev x y]

lemma UnitAt.div (r : Box R) (u : UnitAt R x) (v : UnitAt R y) :
    UnitAt R (x/y) := by
  rw [div_eq_mul_inv]
  exact UnitAt.mul r u v.inv

lemma UnitAt.pow (r : Box R) (u : UnitAt R x) (n : ℕ) : UnitAt R (x ^ n) := by
  silk [inv_pow x n]

lemma Box.int_mem (r : Box R) (n : ℤ) : (n : F) ∈ R := by
  simpa using zsmul_mem r.one_mem n

lemma Box.nat_mem (r : Box R) (n : ℕ) : (n : F) ∈ R := by
  simpa using r.int_mem n

lemma Box.zero_prime (r : Box R) : PrimeAt R 0 :=
  ⟨r, by silk, by silk, fun _ _ => by silk⟩

lemma Local.closed (h : Local R m) (p : Pocket R I) (g : ¬1 ≤ I) : I ≤ m := by
  intro x hx
  silk [x⁻¹]

lemma Local.maxAt (h : Local R m) : MaxAt R m :=
  ⟨h.box, h.pocket, h.proper, fun _ p _ g => h.closed p g⟩

lemma MaxAt.one_add (h : MaxAt R m) (p : Pocket R I) (g : ¬I ≤ m) :
    1 ≤ I + m := by
  by_contra hn
  exact g (by silk [h.maximal (by silk) (by silk) hn])

lemma MaxAt.field (h : MaxAt R m) (hx : x ∈ R) (g : x ∉ m) :
    ∃ y ∈ R, x*y - 1 ∈ m := by
  have k : 1 ≤ ⌜x⌝ * R + m := h.one_add (by silk) (by silk)
  obtain ⟨a, ha, e⟩ := Span.mem_add_iff.mp (Span.one_le.mp k)
  obtain ⟨y, hy, rfl⟩ := mem_atom_mul.mp ha
  exact ⟨y, hy, by silk⟩

lemma MaxAt.prime (h : MaxAt R m) : PrimeAt R m := by
  refine ⟨h.box, h.pocket, h.proper, fun x y hx _ _ => ?_⟩
  refine or_iff_not_imp_left.mpr fun g => ?_
  obtain ⟨_,_,_⟩ := h.field hx g
  silk

lemma PrimeAt.contract (p : PrimeAt R P) (s : Box S) (le : S ≤ R) : PrimeAt S (S ⊓ P) :=
  ⟨s, by silk, by silk, fun _ _ => by silk⟩

lemma Box.maxAt (r : Box R) (p : Pocket R I) (g : ¬1 ≤ I) :
    ∃ m, MaxAt R m ∧ I ≤ m := by
  let s := {J | Pocket R J ∧ ¬1 ≤ J}
  have base : I ∈ s := ⟨p, g⟩
  refine (zorn_le_nonempty₀ s ?_ I base).imp ?_
  swap
  · exact fun m ⟨le,h,max⟩ => ⟨⟨r, h.1, h.2, fun _ q l b => max ⟨q,b⟩ l⟩, le⟩
  intro c sub chain y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  let A := fun i : c => i.val
  refine ⟨⨆ i, A i, ⟨⟨Over.iSup fun i => (sub i.prop).1.over,
    iSup_le fun i => (sub i.prop).1.le⟩, ?_⟩, fun z hz => le_iSup A ⟨z,hz⟩⟩
  have d : Directed (· ≤ ·) A := chain.directedOn.directed_val
  intro leak
  obtain ⟨i, hi⟩ := (Span.directed_mem_iSup d).mp (Span.one_le.mp leak)
  exact (sub i.prop).2 (Span.one_le.mpr hi)

end Pocket

end OAI.NumberTheory.RankCircuits.XL.Silk
