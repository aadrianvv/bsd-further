/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs

/-!
# Elementary division tower API

* Scalar, multiplication and nondegeneracy lemmas
* Künneth equivalence, induction, and extending a balanced pairing
* Pencil operations
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.BSD.RADCOM.Tower

variable {T : Tower} {W V : HMat ℕ} {s t : T.A}

section Basic

variable [T.BasicLaws]

lemma mem_H_zero : s ∈ T.H 0 ↔ ∃ x : KB, algebraMap KB T.A x = s := by
  rw [T.H_zero, Submodule.mem_one]

lemma scalar_mem (x : KB) : algebraMap KB T.A x ∈ T.H 0 :=
  T.mem_H_zero.mpr ⟨x,rfl⟩

lemma one_mem : (1 : T.A) ∈ T.H 0 := by simpa using T.scalar_mem 1

lemma pow_mem (hs : s ∈ T.H W) (n : ℕ) : s ^ n ∈ T.H (n • W) := by
  induction n with
  | zero => simpa using T.one_mem
  | succ n ih => rw [pow_succ, succ_nsmul]; exact T.mul_mem ih hs

lemma pts_nonempty : T.pts.Nonempty := by
  by_contra! h
  exact (one_ne_zero : (1:T.A) ≠ 0) (T.pts_ext (by simp [h]))

end Basic

section Kunneth

variable [T.BasicLaws] {I J : Finset ℕ}

def kunneth (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J) :
    ((T.H W) ⊗[KB] (T.H V)) ≃ₗ[KB] T.H (W+V) :=
  (LinearEquiv.ofInjective (T.tensorMul W V) (T.tensorMul_injective hW hV h)).trans
    (LinearEquiv.ofEq _ _ (T.tensorMul_range hW hV h))

@[simp]
lemma kunneth_tmul (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    (x : T.H W) (y : T.H V) :
    (T.kunneth hW hV h (x ⊗ₜ y) : T.A) = (x : T.A) * y := T.tensorMul_tmul x y

/-- Prove something additive on a split width by testing products. -/
@[elab_as_elim]
lemma kunneth_induction (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    {motive : ∀ x : T.A, x ∈ T.H (W+V) → Prop} {x} (hx : x ∈ T.H (W+V))
    (mul : ∀ s t (hs : s ∈ T.H W) (ht : t ∈ T.H V), motive (s*t) (T.mul_mem hs ht))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) (add_mem hx hy)) :
    motive x hx := by
  let e := T.kunneth hW hV h
  suffices ∀ z, motive (e z) (e z).property by
    obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
    simpa only [hz] using this z
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s t => simpa [e] using mul s t s.property t.property
  | add a b ha hb => simpa using add _ _ _ _ ha hb

/-- Extend a balanced additive pairing to an additive map. Only values on
`T.H (W+V)` are determined. -/
lemma kunneth_lift (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    {G : Type*} [AddCommGroup G] (f : T.A → T.A → G)
    (hL : ∀ a ∈ T.H W, ∀ b ∈ T.H W, ∀ c ∈ T.H V, f (a+b) c = f a c + f b c)
    (hR : ∀ a ∈ T.H W, ∀ b ∈ T.H V, ∀ c ∈ T.H V, f a (b+c) = f a b + f a c)
    (hB : ∀ (r : KB), ∀ a ∈ T.H W, ∀ b ∈ T.H V, f (r • a) b = f a (r • b)) :
    ∃ g : T.A →+ G, ∀ a ∈ T.H W, ∀ b ∈ T.H V, g (a*b) = f a b := by
  let f₀ (a : T.H W) : T.H V →+ G := AddMonoidHom.mk' (fun b => f a b)
    (fun b c => hR a a.property b b.property c c.property)
  let f₁ : T.H W →+ T.H V →+ G := AddMonoidHom.mk' f₀
    fun a b => AddMonoidHom.ext fun c => hL a a.property b b.property c c.property
  let f₂ := TensorProduct.liftAddHom (R := KB) f₁
    (fun r a b => hB r a a.property b b.property)
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective
    (K := KB) (V := T.H W ⊗[KB] T.H V) (V' := T.A) (T.tensorMul W V)
    (LinearMap.ker_eq_bot_of_injective (T.tensorMul_injective hW hV h))
  refine ⟨f₂.comp j.toAddMonoidHom, fun a ha b hb => ?_⟩
  let x : T.H W := ⟨a,ha⟩
  let y : T.H V := ⟨b,hb⟩
  change f₂ (j ((x:T.A) * y)) = f₁ x y
  rw [← T.tensorMul_tmul, ← LinearMap.comp_apply, hj, LinearMap.id_apply]
  exact TensorProduct.liftAddHom_tmul ..

end Kunneth

namespace Bpf

lemma symm (h : T.Bpf s t) : T.Bpf t s := fun p hp => (h p hp).symm

lemma pow_left (h : T.Bpf s t) (n : ℕ) : T.Bpf (s ^ n) t := by
  intro p hp
  rw [map_pow]
  exact (h p hp).imp (pow_ne_zero _) id

lemma pow_right (h : T.Bpf s t) (n : ℕ) : T.Bpf s (t ^ n) :=
  (h.symm.pow_left n).symm

lemma pow (h : T.Bpf s t) (n : ℕ) : T.Bpf (s ^ n) (t ^ n) :=
  (h.pow_left n).pow_right n

variable [T.BasicLaws]

lemma ne (h : T.Bpf s t) : s ≠ 0 ∨ t ≠ 0 := by
  obtain ⟨p,hp⟩ := T.pts_nonempty
  exact (h p hp).imp (fun hn hz => hn (hz ▸ map_zero p))
    (fun hn hz => hn (hz ▸ map_zero p))

lemma cancel {a b : T.A} (h : T.Bpf s t) (hs : s*a = s*b) (ht : t*a = t*b) :
    a = b := by
  apply T.pts_ext
  intro p hp
  rcases h p hp with hn | hn
  · exact mul_left_cancel₀ hn (by simpa using congrArg p hs)
  · exact mul_left_cancel₀ hn (by simpa using congrArg p ht)

lemma pull {P : QMat ℕ ℕ} (h : T.Bpf s t) (hP : P.Allowed) :
    T.Bpf (T.pull P s) (T.pull P t) := fun _ hp => h _ (T.pull_pts hP hp)

end Bpf

namespace Pencil

lemma symm (h : T.Pencil W s t) : T.Pencil W t s :=
  ⟨h.right, h.left, h.bpf.symm⟩

section Basic

variable [T.BasicLaws]

lemma ne (h : T.Pencil W s t) : s ≠ 0 ∨ t ≠ 0 := h.bpf.ne

lemma allowed (h : T.Pencil W s t) : W.Allowed :=
  h.ne.elim (T.allowed h.left) (T.allowed h.right)

lemma pow (h : T.Pencil W s t) (n : ℕ) : T.Pencil (n • W) (s ^ n) (t ^ n) :=
  ⟨T.pow_mem h.left n, T.pow_mem h.right n, h.bpf.pow n⟩

lemma pull {P : QMat ℕ ℕ} (h : T.Pencil W s t) (hP : P.Allowed) :
    T.Pencil (W.pull P) (T.pull P s) (T.pull P t) :=
  ⟨T.pull_mem hP h.left, T.pull_mem hP h.right, h.bpf.pull hP⟩

end Basic

variable [T.Laws]

lemma nonneg (h : T.Pencil W s t) : 0 ≤ W :=
  h.ne.elim (T.nonneg h.left) (T.nonneg h.right)

lemma kernel {a b : T.A} (h : T.Pencil W s t) (ha : a ∈ T.H V) (hb : b ∈ T.H V)
    (he : s*b = t*a) : ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u :=
  T.pencil_kernel h ha hb he

end Pencil

lemma sx_pencil [T.BasicLaws] (i : ℕ) :
    T.Pencil ((2:ℕ) • HMat.diagId {i}) (T.sx i) (T.sz i ^ 2) :=
  ⟨T.sx_mem i, T.pow_mem (T.sz_mem i) 2, (T.sx_bpf i).pow_right 2⟩

end OAI.NumberTheory.BSD.RADCOM.Tower
