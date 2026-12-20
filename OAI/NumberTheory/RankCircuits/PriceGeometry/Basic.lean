/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

variable (p : Price W v)

/-- Pair distance. -/
def d (_p : Price W v) (a b : S) : ℝ := W {a,b}

lemma d_nonneg (a b : S) : 0 ≤ p.d a b :=
  p.width_nonneg _ (by simp)

@[simp] lemma d_self (a : S) : p.d a a = 0 := by
  simp [d,p.width_singleton]

lemma d_comm (a b : S) : p.d a b = p.d b a := by
  unfold d
  rw [Finset.pair_comm]

lemma unit_d : (QPrice.ofUnitPrice p).dist = p.d := by
  funext a b
  exact QPrice.ofPrice_width _ _ _ (by simp)

lemma d_triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c := by
  rw [← p.unit_d]
  exact QPrice.dist_triangle _ _ _ _

lemma isPseudo : WireGeometry.IsPseudo p.d := ⟨p.d_self,p.d_comm,p.d_triangle⟩

/-- Pull back the price along a map on sites. -/
def pull (f : T → S) : Price (fun s => W (s.image f)) v where
  val L t := p.val (L.map f) t
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M t u := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c t := p.val_smul _ c t
  mono_kernel hf := p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f)
  width_nonneg _ hs := p.width_nonneg _ (hs.image f)
  width_singleton a := by simp [p.width_singleton]
  direct := by
    intro _ _ _ _ s L t hs hL ht
    refine p.direct (hs.image f) ?_ ?_
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    intro b hb i j x y h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact ht a ha i j x y (h a rfl)


lemma pull_val (f : T → S) [Finite X] (L : Layout T X) (t : X → K) :
    (p.pull f).val L t = p.val (L.map f) t := rfl

@[simp] lemma pull_d (f : T → S) (a b : T) :
    (p.pull f).d a b = p.d (f a) (f b) := by
  simp [d]

variable {p}
variable {W' : Finset T → ℝ} {W'' : Finset U → ℝ}
variable {q : Price W' v} {r : Price W'' v}
variable {f : S → T} {g : T → U}

/-- Price extension, along a map from old to new sites. -/
def Extends (q : Price W' v) (f : S → T) (p : Price W v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
    q.val (L.map f) t = p.val L t

lemma Extends.width (h : q.Extends f p) {s : Finset S} (hs : s.Nonempty) :
    W' (s.image f) = W s := by
  have := hs.to_subtype
  have hh : (q.pull f).val (Layout.shared ((↑) : s → S) (Fin 2)) (shared s _ _) = _
    := h _ _
  rw [val_shared,p.val_shared] at hh
  rw [show Finset.univ.image ((↑) : s → S) = s by ext; simp] at hh
  exact (mul_left_inj' (Real.log_pos (by simp)).ne').mp (WithBot.coe_injective hh)

lemma Extends.d (h : q.Extends f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := by
  simpa [Price.d] using h.width (s := {a,b}) (by simp)

lemma Extends.trans (h : r.Extends g q) (h' : q.Extends f p) :
    r.Extends (g ∘ f) p :=
  fun L t => by rw [Layout.map_comp, h _ _, h' _ _]


lemma Extends.refl (p : Price W v) : p.Extends id p :=
  fun L _ => by rw [Layout.map_id]

lemma Extends.pull {a : U → T} {b : S → U}
    (h : q.Extends (a ∘ b) p) : (q.pull a).Extends b p :=
  fun L t => by rw [pull_val, ← Layout.map_comp]; exact h L t

lemma Extends.congr (h : q.Extends f p) {f' : S → T} (he : ∀ x, q.d (f' x) (f x) = 0) :
    q.Extends f' p := by
  intro X _ L t
  rw [← h L t]
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  rw [q.val_eq_real _ ht, q.val_eq_real _ ht]
  congr 1
  have hh := q.move_le L t f' f (show ∀ x ∈ L.supp, _ ≤ (0:ℝ) from fun x _ => (he x).le)
  simpa [sub_eq_zero] using hh

lemma exists_powAV (p : Price W v) {r : ℝ} (hr : 0 < r) :
    ∃ v' : AbsoluteValue K ℝ, IsNonarchimedean v' ∧
      ∀ x, scaleBot r (logBot (v x)) = logBot (v' x) :=
  QPrice.exists_target p.ultra hr.le

def scalePow (p : Price W v) {r : ℝ} (hr : 0 < r) {v' : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v' ∧ ∀ x, scaleBot r (logBot (v x)) = logBot (v' x)) :
    Price (r • W) v' where
  val L t := scaleBot r (p.val L t)
  ultra := hv.1
  val_eq_bot := scaleBot_eq_bot.trans p.val_eq_bot
  val_tmul _ _ _ _ := by rw [p.val_tmul, scaleBot_add]
  val_smul L c t := by rw [p.val_smul, scaleBot_add, hv.2]
  mono_kernel hf hi h := scaleBot_mono hr.le (p.mono_kernel hf (by
    intro i
    rw [← logBot_le_logBot (v.nonneg _) zero_le_one, ← scaleBot_le_scaleBot hr,
      hv.2, logBot_one, scaleBot_zero, ← logBot_one]
    exact logBot_mono (v'.nonneg _) (hi i)) h)
  width_nonneg _ hs := mul_nonneg hr.le (p.width_nonneg _ hs)
  width_singleton a := by simp [p.width_singleton]
  direct hs hL ht := by rw [p.direct hs hL ht, scaleBot_soft hr]; rfl

def scale_triv (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r) :
    Price (r • W) (trivAV K) :=
  scalePow p hr ⟨p.ultra, by intro x; rw [trivAV_apply]; split <;> simp⟩

@[simp] lemma scale_triv_d (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r) (a b : S) :
    (p.scale_triv hr).d a b = r * p.d a b := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
