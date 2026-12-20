/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Den

/-! # Finite generation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

namespace FG

lemma hull (R : Span F) {s : Set F} (fin : s.Finite) : FG R (R * hull s) :=
  ⟨fin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

lemma over (h : FG R M) (r : Box R) : Over R M := by
  obtain ⟨s,rfl⟩ := h
  silk

lemma zero (R : Span F) : FG R 0 := by
  simpa [hull_empty] using hull R Set.finite_empty

lemma atom (R : Span F) (x : F) : FG R (R * ⌜x⌝) := by
  rw [← hull_singleton]
  exact hull R (Set.finite_singleton x)

lemma self (R : Span F) : FG R R := by simpa using atom R 1

lemma add (h : FG R M) (g : FG R N) : FG R (M + N) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  rw [← mul_add, ← hull_union]
  exact hull R (s.finite_toSet.union t.finite_toSet)

lemma induction {p : Span F → Prop}
    (zero : p 0)
    (step : ∀ ⦃L⦄, FG R L → p L → ∀ x : F, p (R * ⌜x⌝ + L))
    (h : FG R M) : p M := by
  classical
  obtain ⟨s,rfl⟩ := h
  induction s using Finset.induction_on with
  | empty => simpa [hull_empty]
  | @insert x s _ ih =>
    rw [Finset.coe_insert, hull_insert, mul_add]
    exact step (hull R s.finite_toSet) ih x

lemma mul_atom (h : FG R M) (x : F) : FG R (M * ⌜x⌝) := by
  refine induction (p := fun M => FG R (M * ⌜x⌝)) ?_ ?_ h
  · rw [zero_mul]; exact zero _
  · intro L _ g y
    rw [add_mul, mul_assoc, ← atom_mul]
    exact add (atom _ _) g

lemma mul_via (h : FG R (M * S)) (g : FG S N) : FG R (M * N) := by
  refine induction (p := fun N => FG R (M * N)) ?_ ?_ g
  · rw [mul_zero]; exact zero _
  · intro L _ k x
    rw [mul_add, ← mul_assoc]
    exact add (h.mul_atom _) k

lemma trans (h : FG R S) (g : FG S M) : FG R M := by
  rw [← one_mul M]
  exact mul_via (by simpa) g

lemma mul (h : FG R M) (g : FG R N) (r : Box R) : FG R (M * N) :=
  mul_via (by rwa [show M * R = M by silk [h.over r]]) g

lemma pow (h : FG R M) (r : Box R) {n : ℕ} (hn : 0 < n) : FG R (M ^ n) := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ i hi ih => rw [pow_succ]; exact mul ih h r

lemma extend (h : FG R M) (r : Box R) (s : Box S) (le : R ≤ S) : FG S (S * M) := by
  exact mul_via (by rw [show S * R = S by silk]; exact self S) h

lemma enlarge (h : FG R M) (r : Box R) (s : Box S) (le : R ≤ S) (e : Over S M) :
    FG S M := by
  rw [← show S * M = M by silk]
  exact h.extend r s le

lemma den {t : Set F} (h : FG R M) (d : Denom R t) : FG (den R t) (den M t) := by
  rw [d.den_eq_mul (h.over d.box)]
  exact h.extend d.box d.box_den d.le_den

lemma loc (h : FG R M) (p : PrimeAt R P) : FG (loc R P) (loc R P * M) :=
  h.extend p.box p.box_loc p.le_loc

lemma compact (h : FG R M) (r : Box R)
    {ι : Sort*} [Nonempty ι] {f : ι → Span F}
    (d : Directed (· ≤ ·) f) (o : ∀ i, Over R (f i)) (w : M ≤ ⨆ i, f i) :
    ∃ i, M ≤ f i := by
  refine induction (p := fun M => M ≤ ⨆ i, f i → ∃ i, M ≤ f i) ?_ ?_ h w
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun _ => ⟨i, bot_le⟩
  · intro L _ e x _
    obtain ⟨i,_⟩ := e (by silk)
    have : x ∈ ⨆ i, f i := by silk
    obtain ⟨j,_⟩ := (Span.directed_mem_iSup d).mp this
    obtain ⟨k,_,_⟩ := d i j
    exact ⟨k, by silk [o k]⟩

lemma clear (h : FG R M) {s : Set F} (d : Denom R s)
    (o : Over R N) (le : M ≤ Silk.den N s) :
    ∃ a ∈ s, ⌜a⌝ * M ≤ N := by
  refine induction (p := fun M => M ≤ Silk.den N s → ∃ a ∈ s, ⌜a⌝ * M ≤ N)
    (fun _ => ⟨1,d.one, by silk⟩) ?_ h le
  intro L _ e x _
  obtain ⟨a,ha,_⟩ := e (by silk)
  have : x ∈ Silk.den N s := by silk [d.box]
  obtain ⟨b,hb,_⟩ := (d.den_mem_iff o).mp this
  exact ⟨a*b,d.mul ha hb, by silk +rotate [d.le ha,d.le hb]⟩

end FG

end OAI.NumberTheory.RankCircuits.XL.Silk
