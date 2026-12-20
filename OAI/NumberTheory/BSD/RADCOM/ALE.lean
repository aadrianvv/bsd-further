/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
An additive asymptotic inequality for real-valued functions along filters.
-/

@[expose] public section
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

variable {α β : Type*}

/-- Asymptotically ≤, with *additive* error arbitrarily small.
`f ≤ᵃ[l] g` (notation scope BSD). Useful for limsup/liminf inequalities,
particularly when limits of terms may not individually exist. -/
def ALE (l : Filter α) (f g : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε

scoped notation:50 f " ≤ᵃ[" l:50 "] " g:50 => ALE l f g

namespace ALE

variable {l : Filter α} {m : Filter β} {f g h k : α → ℝ} {a b : ℝ}

theorem of_eventually (h : ∀ᶠ x in l, f x ≤ g x) : f ≤ᵃ[l] g :=
  fun _ hε => h.mono fun _ hx => hx.trans (le_add_of_nonneg_right hε.le)

theorem of_forall (h : ∀ x, f x ≤ g x) : f ≤ᵃ[l] g :=
  of_eventually (.of_forall h)

@[refl] theorem refl (f : α → ℝ) : f ≤ᵃ[l] f := of_forall fun _ => le_rfl

theorem rfl : f ≤ᵃ[l] f := refl _

theorem trans (hfg : f ≤ᵃ[l] g) (hgh : g ≤ᵃ[l] h) : f ≤ᵃ[l] h := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hgh _ (half_pos hε)] with x hx hx'
  exact hx.trans (by grw [hx', add_assoc, add_halves])

instance : Trans (ALE l) (ALE l) (ALE l) := ⟨trans⟩
instance : Trans (ALE l) (EventuallyLE l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k)⟩
instance : Trans (EventuallyLE l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h).trans k⟩
instance : Trans (EventuallyEq l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h.le).trans k⟩
instance : Trans (ALE l) (EventuallyEq l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k.le)⟩

theorem const (hab : a ≤ b) : (fun _ => a) ≤ᵃ[l] (fun _ => b) :=
  of_forall fun _ => hab

theorem le_const [l.NeBot] (hab : (fun _ => a) ≤ᵃ[l] (fun _ => b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => (hab ε hε).exists.choose_spec

theorem filter_mono (hfg : f ≤ᵃ[l] g) {l' : Filter α} (h : l' ≤ l) : f ≤ᵃ[l'] g :=
  fun ε hε => h (hfg ε hε)

theorem comp_tendsto (hfg : f ≤ᵃ[l] g) {v : β → α} (hv : Tendsto v m l) :
    (fun x => f (v x)) ≤ᵃ[m] (fun x => g (v x)) :=
  fun ε hε => hv.eventually (hfg ε hε)

theorem of_eps (h : ∀ ε : ℝ, 0 < ε → f ≤ᵃ[l] (fun x => g x + ε)) : f ≤ᵃ[l] g := by
  intro ε hε
  simpa [add_assoc] using h _ (half_pos hε) _ (half_pos hε)

/-- Useful with any pointwise linear combination:
comparison of differences suffices to transfer an asymptotic inequality. -/
theorem mono_sub (hfg : f ≤ᵃ[l] g)
    (hle : ∀ᶠ x in l, h x - k x ≤ f x - g x) : h ≤ᵃ[l] k :=
  fun ε hε => (hle.and (hfg ε hε)).mono fun _ hx =>
    sub_le_iff_le_add'.mp (hx.1.trans (sub_le_iff_le_add'.mpr hx.2))

theorem mono_sub' (hfg : f ≤ᵃ[l] g)
    (hle : ∀ x, h x - k x ≤ f x - g x) : h ≤ᵃ[l] k :=
  hfg.mono_sub (.of_forall hle)

theorem congr (hfg : f ≤ᵃ[l] g) (hf : f =ᶠ[l] h) (hg : g =ᶠ[l] k) : h ≤ᵃ[l] k :=
  calc h =ᶠ[l] f := hf.symm
    _ ≤ᵃ[l] g := hfg
    _ =ᶠ[l] k := hg

theorem neg (hfg : f ≤ᵃ[l] g) : (fun x => -g x) ≤ᵃ[l] (fun x => -f x) :=
  hfg.mono_sub' fun _ => le_of_eq (neg_sub_neg _ _)

theorem add (hfg : f ≤ᵃ[l] g) (hhk : h ≤ᵃ[l] k) :
    (fun x => f x + h x) ≤ᵃ[l] (fun x => g x + k x) := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hhk _ (half_pos hε)] with x hx hx'
  grw [hx, hx', add_add_add_comm, add_halves]

theorem sub (hfg : f ≤ᵃ[l] g) (hhk : h ≤ᵃ[l] k) :
    (fun x => f x - k x) ≤ᵃ[l] (fun x => g x - h x) := hfg.add hhk.neg

theorem sum {s : Finset β} {F G : β → α → ℝ} (h : ∀ i ∈ s, F i ≤ᵃ[l] G i) :
    (fun x => ∑ i ∈ s, F i x) ≤ᵃ[l] (fun x => ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul_of_bdd (hfg : f ≤ᵃ[l] g)
    (hn : ∀ᶠ x in l, 0 ≤ h x) (hb : IsBoundedUnder (· ≤ ·) l h) :
    (fun x => h x * f x) ≤ᵃ[l] (fun x => h x * g x) := by
  obtain ⟨b, hb⟩ := hb
  change ∀ᶠ x in l, h x ≤ b at hb
  obtain ⟨c, hc⟩ := exists_gt (Max.max b 0)
  obtain ⟨hbc,hc⟩ := max_lt_iff.mp hc
  intro ε hε
  filter_upwards [hfg _ (div_pos hε hc), hn, hb] with x hx hnx hbx
  nlinarith [mul_le_mul_of_nonneg_left hx hnx, mul_div_cancel₀ ε hc.ne',
    mul_nonneg (sub_nonneg.2 (hbx.trans hbc.le)) (div_pos hε hc).le]

theorem const_mul (hfg : f ≤ᵃ[l] g) (ha : 0 ≤ a) :
    (fun x => a * f x) ≤ᵃ[l] (fun x => a * g x) :=
  hfg.mul_of_bdd (.of_forall fun _ => ha) ⟨a, eventually_map.mpr (.of_forall fun _ => le_rfl)⟩

theorem mul_const (hfg : f ≤ᵃ[l] g) (ha : 0 ≤ a) :
    (fun x => f x * a) ≤ᵃ[l] (fun x => g x * a) := by
  simpa only [mul_comm a] using hfg.const_mul ha

theorem eventually_lt (hfa : f ≤ᵃ[l] (fun _ => a)) (hab : a < b) :
    ∀ᶠ x in l, f x < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  filter_upwards [hfa _ (sub_pos.mpr hac)] with x hx
  exact hx.trans_lt (by simpa using hcb)

theorem eventually_gt (haf : (fun _ => a) ≤ᵃ[l] f) (hba : b < a) :
    ∀ᶠ x in l, b < f x := by
  simpa using haf.neg.eventually_lt (neg_lt_neg hba)

theorem tendsto (haf : (fun _ => a) ≤ᵃ[l] f) (hfa : f ≤ᵃ[l] (fun _ => a)) :
    Tendsto f l (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ => haf.eventually_gt, fun _ => hfa.eventually_lt⟩

theorem _root_.Filter.Tendsto.ale (hf : Tendsto f l (𝓝 a)) :
    f ≤ᵃ[l] (fun _ => a) :=
  fun _ hε => hf.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))

theorem _root_.Filter.Tendsto.ge_ale (hf : Tendsto f l (𝓝 a)) :
    (fun _ => a) ≤ᵃ[l] f := by
  simpa using hf.neg.ale.neg

theorem le [l.NeBot] (hfg : f ≤ᵃ[l] g)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) : a ≤ b :=
  (hf.ge_ale.trans (hfg.trans hg.ale)).le_const

theorem tendsto_sub (hfg : f ≤ᵃ[l] g) (hgf : g ≤ᵃ[l] f) :
    Tendsto (fun x => f x - g x) l (𝓝 0) :=
  tendsto (hgf.mono_sub' fun _ => by simp) (hfg.mono_sub' fun _ => by simp)

/-- Positive part of discrepancy tends to zero. -/
theorem tendsto_max_zero (hfg : f ≤ᵃ[l] g) :
    Tendsto (fun x => Max.max (f x - g x) 0) l (𝓝 0) :=
  tendsto (of_forall fun x => le_max_right ..) fun ε hε =>
    (hfg ε hε).mono fun _ hx => by
      rw [zero_add]
      exact max_le (sub_le_iff_le_add'.mpr hx) hε.le

theorem curry {F G : α × β → ℝ}
    (h : ∀ᶠ x in l, (fun y => F (x,y)) ≤ᵃ[m] (fun y => G (x,y))) :
    F ≤ᵃ[l.curry m] G :=
  fun ε hε => eventually_curry_iff.mpr (h.mono fun _ hx => hx ε hε)

theorem curry_fst (hfg : f ≤ᵃ[l] g) :
    (fun p => f p.1) ≤ᵃ[l.curry m] (fun p => g p.1) :=
  hfg.comp_tendsto (tendsto_fst.mono_left curry_le_prod)

theorem const_left_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, (fun _ => v i) ≤ᵃ[l] f) :
    (fun _ => a) ≤ᵃ[l] f := by
  intro ε hε
  obtain ⟨i, hi, hi'⟩ := (h.and (hv.ge_ale _ (half_pos hε))).exists
  filter_upwards [hi _ (half_pos hε)] with x hx
  exact hi'.trans (by grw [hx, add_assoc, add_halves])

theorem const_right_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, f ≤ᵃ[l] (fun _ => v i)) :
    f ≤ᵃ[l] (fun _ => a) := by
  simpa using (const_left_limit hv.neg (h.mono fun _ hi => hi.neg)).neg

end ALE
end OAI.NumberTheory.BSD.RADCOM

/-! Companion lemmas on iterated limits in a topological space. -/

namespace Filter

variable {α β X : Type*} [TopologicalSpace X]
  {l : Filter α} {m : Filter β} {f : α × β → X} {g : α → X} {x : X}

theorem Tendsto.curry_nhds (hg : Tendsto g l (𝓝 x))
    (hf : ∀ᶠ i in l, Tendsto (fun j => f (i,j)) m (𝓝 (g i))) :
    Tendsto f (l.curry m) (𝓝 x) :=
  fun _ hs => eventually_curry_iff.mpr
    ((hf.and (hg.eventually (eventually_eventually_nhds.mpr hs))).mono fun _ hi => hi.1 hi.2)

end Filter
