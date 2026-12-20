/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.ShaFiniteness.Flags.Layered
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

private lemma pair_eq_prod {X : Type*} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y := by
  have hf : Layered (fun z : X => pair z y) := Layered.pair_left y
  have hg : Layered (fun z : X => len y * len z) := Layered.len.const_mul (len y)
  have ht : pair (ind (⊤ : Obj X)) y = len y * len (ind (⊤ : Obj X)) := by
    simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]
  rw [mul_comm]
  exact le_antisymm
    (hf.le hg ht x fun t => by simpa only [len_ind, mul_comm] using (h t).le)
    (hg.le hf ht.symm x fun t => by simpa only [len_ind, mul_comm] using (h t).ge)

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y := by
  refine pair_eq_prod S.normalized x y fun s => ?_
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod S.normalized _ _ fun t => by
    rw [pair_ind, len_ind, inf_comm, S.indep h (hx s) (hy t), mul_comm]

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd,
    add_mul]

lemma rotates_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle, S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc, move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_comm, (S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x', pair_comm y', (S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle, S.pair_eq h hx hy', S.pair_eq h.symm hy hx']
  ring

/-- Squared distances add if the two flags in the first block have the same mean.
No hypothesis on the means of the second block. -/
lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq,
    S.pair_rect h hx hy hx' hy', size_sq_cadd, size_sq_cadd,
    S.pair_eq h hx hy, S.pair_eq h hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

/-- Combine two classical families supported on disjoint blocks. -/
lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  let Z := {z | ∃ x ∈ X, S.On A x ∧ ∃ y ∈ Y, S.On B y ∧ cadd x y = z}
  suffices ConeFlat Z by
    obtain ⟨T, incl, hT⟩ := this.exists_max
    exact ⟨T, hT,
      fun x fx hx => incl ⟨x, fx, hx, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩,
      fun y fy hy => incl ⟨0, hX.zero_mem, S.on_zero A, y, fy, hy, zero_cadd _⟩⟩
  constructor
  · exact ⟨0, hX.zero_mem, S.on_zero A, 0, hY.zero_mem, S.on_zero B, cadd_zero _⟩
  · rintro _ ⟨x, fx, hx, y, fy, hy, rfl⟩ t
    rw [dil_cadd]
    exact ⟨_, hX.dil_mem fx t, hx.dil _, _, hY.dil_mem fy t, hy.dil _, rfl⟩
  · rintro _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_, hX.cadd_mem fx fx', hx.cadd hx', _, hY.cadd_mem fy fy', hy.cadd hy', rfl⟩
  · rintro _ _ _ ⟨x, fx, hx, y, fy, hy, rfl⟩ ⟨x', fx', hx', y', fy', hy', rfl⟩
      ⟨u, fu, hu, v, fv, hv, rfl⟩
    rw [S.interchange h hx hy hx' hy', S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv, S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu, hY.linear fy fy' fv, len_cadd, len_cadd]
    ring

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end OAI.NumberTheory.ShaFiniteness
