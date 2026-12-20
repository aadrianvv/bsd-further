/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Flow.Pack

/-!
# Independent products of decks

See `Flow.Deck`. Arbitrary finite products, their interaction with rank,
entropy, domination, and the explicit presentations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow} {I : Type} [Fintype I]

/-! Swapping one factor out of a context product. -/

namespace Ctx

section Exchange
variable (c : I → F.Ctx) [DecidableEq I] (i : I)

private def exchIndexFn : (pi c).I ⊕ (c i).I → (pi c).I ⊕ (c i).I
  | .inl ⟨j, k⟩ => if h : j = i then .inr (h ▸ k) else .inl ⟨j, k⟩
  | .inr k => .inl ⟨i, k⟩

private theorem exchIndex_inv : Function.Involutive (exchIndexFn c i) := by
  rintro (⟨j, k⟩ | k)
  · by_cases h : j = i
    · subst j; simp [exchIndexFn]
    · simp [exchIndexFn, h]
  · simp [exchIndexFn]

private def exchFn (p : (pi c).Ω × (c i).Ω) : (pi c).Ω × (c i).Ω :=
  (Function.update p.1 i p.2, p.1 i)

private theorem exch_inv : Function.Involutive (exchFn c i) := by
  intro p
  simp [exchFn]

/-- Trade an index for its fresh independent copy. -/
theorem exchange {A : Type} (s : ∀ i, (c i).I → ℝ) (f : (pi c).Ω → A) :
    Deck.mk ((pi c).prod (c i))
      (Sum.elim (fun k ↦ s k.1 k.2) (s i))
      (fun p ↦ f (Function.update p.1 i p.2)) =
    Deck.mk (pi c) (fun k ↦ s k.1 k.2) f := by
  let d := (pi c).prod (c i)
  let t : d.I → ℝ := Sum.elim (fun k ↦ s k.1 k.2) (s i)
  let a := (exchIndex_inv c i).toPerm _
  let b := (exch_inv c i).toPerm _
  have aligned k :
      d.desk k = d.desk (exchIndexFn c i k) ∧ t k = t (exchIndexFn c i k) ∧
      ∀ p, d.sym k p ≍ d.sym (exchIndexFn c i k) (b p) := by
    rcases k with (⟨j, k⟩ | k)
    · by_cases h : j = i
      · subst j
        rw [exchIndexFn, dite_eq_left rfl]
        exact ⟨rfl, rfl, fun _ ↦ .refl _⟩
      · rw [exchIndexFn, dite_eq_right h]
        refine ⟨rfl, rfl, fun p ↦ ?_⟩
        change (c j).sym k (p.1 j) ≍ (c j).sym k (Function.update p.1 i p.2 j)
        rw [Function.update_of_ne h]

    · refine ⟨rfl, rfl, fun p ↦ ?_⟩
      change (c i).sym k p.2 ≍ (c i).sym k (Function.update p.1 i p.2 i)
      rw [Function.update_self]
  refine Eq.trans ?_ (Deck.fst (pi c) (c i) (fun k ↦ s k.1 k.2) (s i) f)
  exact Deck.reindex d d a b (fun k ↦ (aligned k).1)
    (fun k p ↦ eq_of_heq ((cast_heq ..).trans ((aligned k).2.2 p)))
    (fun k ↦ (aligned k).2.1) (fun _ ↦ rfl)

end Exchange
variable (c : I → F.Ctx) (s : ∀ i, (c i).I → ℝ)

theorem deck_pi_sum {A : Type} [AddCommGroup A] (f : ∀ i, (c i).Ω → A) (u : Finset I) :
    Deck.mk (pi c) (fun k ↦ s k.1 k.2) (fun x ↦ ∑ i ∈ u, f i (x i)) =
    ∑ i ∈ u, Deck.mk (c i) (s i) (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Deck.mk_const, Deck.zero_def]
  | insert i u hi ih =>
    rw [← exchange c i s, Finset.sum_insert hi, add_comm, ← ih, Deck.add_mk]
    congr 1
    funext p
    rw [Finset.sum_insert hi, Function.update_self, add_comm]
    exact congrArg (· + f i p.2) (Finset.sum_congr rfl fun j m ↦
      congrArg (f j) (Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..))

variable [Laws F] (v : Option F.V)

theorem Q_exchange [DecidableEq I] (i) (t : Test (F.ports v) (pi c).Ω) :
    ((pi c).prod (c i)).Q v (Sum.elim (fun k ↦ s k.1 k.2) (s i))
      (t.pull (fun p ↦ Function.update p.1 i p.2)) =
    (pi c).Q v (fun k ↦ s k.1 k.2) t := by
  simpa only [Deck.rank_mk, Test.pull_id] using!
    congrArg (fun x ↦ Deck.rank x v t) (exchange c i s id)


theorem Q_pi (t : ∀ i, Test (F.ports v) (c i).Ω) (u : Finset I) :
    (pi c).Q v (fun k ↦ s k.1 k.2) (∑ i ∈ u, (t i).pull (fun x ↦ x i)) =
    ∑ i ∈ u, (c i).Q v (s i) (t i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [← Q_exchange c s v i, Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    conv => rhs; rw [add_comm, ← Laws.prod]
    congr 1
    rw [Test.add_pull, add_comm, Test.sum_pull, Test.sum_pull, Test.pull_pull]
    congr 1
    · apply Finset.sum_congr rfl
      intro j m
      rw [Test.pull_pull, Test.pull_pull]
      exact congrArg _ (funext fun p ↦ Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..)
    · simp [Function.comp_def]

end Ctx

namespace Test

variable {P : Ports} {A : I → Type}

def pi (t : ∀ i, Test P (A i)) : Test P (∀ i, A i) :=
  ∑ i, (t i).pull (fun x ↦ x i)

theorem exact_pi_le {B : I → Type} (d) (f : ∀ i, A i → B i) :
    (exact d (fun x i ↦ f i (x i)) : Test P _) ≤ pi (fun i ↦ exact d (f i)) :=
  exact_le.mpr (fun _ _ h ↦ funext fun i ↦
    h.eq (f := fun x ↦ f i (x i))
      (le_total (fun j ↦ (exact d (f j)).pull (fun x : ∀ i, A i ↦ x j)) i))

theorem pi_le_exact {B : I → Type} (d) (f : ∀ i, A i → B i) :
    (pi (fun i ↦ exact d (f i)) : Test P _) ≤ exact d (fun x i ↦ f i (x i)) :=
  sum_le.mpr (fun i _ ↦ exact_le.mpr (fun _ _ h ↦ congrFun (h.eq le_rfl) i))

end Test

namespace Deck

variable {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

def pi (x : ∀ i, Deck F (A i)) : Deck F (∀ i, A i) := by
  classical
  exact ∑ i, (x i).map (.single A i)

theorem pi_eq [inst : DecidableEq I] (x : ∀ i, Deck F (A i)) :
    pi x = ∑ i, (x i).map (.single A i) := by
  have e := Subsingleton.elim (Classical.typeDecidableEq I) inst
  unfold pi
  rw [← e]; rfl


variable (x : ∀ i, Deck F (A i))

theorem pi_mk (c : I → F.Ctx) (s : ∀ i, (c i).I → ℝ) (f : ∀ i, (c i).Ω → A i) :
    pi (fun i ↦ mk (c i) (s i) (f i)) =
    mk (.pi c) (fun k ↦ s k.1 k.2) (fun w i ↦ f i (w i)) := by
  classical
  rw [pi_eq]
  simp only [map_mk]
  rw [← Ctx.deck_pi_sum]
  congr 1
  funext w
  exact Finset.univ_sum_single (fun i ↦ f i (w i))

theorem pi_mono {x y : ∀ i, Deck F (A i)} (h : ∀ i, x i ≤ y i) :
    pi x ≤ pi y := by
  classical
  rw [pi_eq, pi_eq]
  exact Finset.sum_le_sum (fun i _ ↦ map_mono _ (h i))

@[simp] theorem retime_pi (h) :
    (pi x).retime h = pi (fun i ↦ (x i).retime h) := by
  classical
  simp [pi_eq]

variable [Laws F]

theorem rank_pi (v) (t : ∀ i, Test (F.ports v) (A i)) :
    (pi x).rank v (.pi t) = ∑ i, (x i).rank v (t i) := by
  choose c s f eq using fun i ↦ (x i).exists_mk
  rw [← funext eq, pi_mk]
  simp only [rank_mk, Test.pi, Test.sum_pull, Test.pull_pull]
  have h := Ctx.Q_pi c s v (fun i ↦ (t i).pull (f i)) Finset.univ
  simp only [Test.pull_pull] at h
  exact h

theorem rank_pi_exact {C : I → Type} (v d) (f : ∀ i, A i → C i) :
    (pi x).rank v (.exact d (fun p i ↦ f i (p i))) =
      ∑ i, (x i).rank v (.exact d (f i)) := by
  rw [← rank_pi]
  exact le_antisymm (rank_mono _ _ (Test.exact_pi_le ..))
    (rank_mono _ _ (Test.pi_le_exact ..))

@[simp] theorem ent_pi : (pi x).ent = ∑ i, (x i).ent := by
  rw [ent, retime_pi]
  exact rank_pi_exact (fun i ↦ (x i).retime (fun _ ↦ 0)) none 1 (fun _ ↦ id)


end Deck

/-! Independent powers -/

namespace Deck

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def block (x : Deck F A) (I : Type) [Fintype I] : Deck F (I → A) :=
  pi (fun _ ↦ x)

def rows (f : A →+ B) (I : Type) : (I → A) →+ (I → B) where
  toFun p i := f (p i)
  map_zero' := funext fun _ ↦ map_zero f
  map_add' _ _ := funext fun _ ↦ map_add f _ _

variable (I) (x y : Deck F A)

theorem block_mono {x y : Deck F A} (h : x ≤ y) : x.block I ≤ y.block I :=
  pi_mono (fun _ ↦ h)

@[simp] theorem ent_block [Laws F] :
    (x.block I).ent = Fintype.card I * x.ent := by simp [block]

end Deck
end OAI.NumberTheory.RankCircuits.Flow
