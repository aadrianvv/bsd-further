/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Finite
public import OAI.NumberTheory.RankCircuits.LT.Amp.Haar
public import OAI.NumberTheory.RankCircuits.LT.Amp.Net

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

open Amp

lemma converges_clip {α : Type*} {l : Filter α} {S : α → Set ι}
    (A : Amp G) (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s) :
    Converges l (fun a => A.push (b.clip (S a))) (A.push (b.clip s)) :=
  converges_push A (fun _ => b.continuous_clip _) (b.continuous_clip _)
    (fun _ => b.tendsto_clip (fun i => tendsto_fst.eventually (h i)) tendsto_snd)

lemma send_within {i} (hi : i ∈ s) (A : Amp (X i)) :
    (A.push (b.send i)).Within (b.zone s) :=
  ((within_univ A).push _).mono (by rintro _ ⟨_,_,rfl⟩; exact b.send_mem hi _)

variable [IsTopologicalGroup G]

lemma amp_commute (d : Disjoint s t) {A B : Amp G}
    (ha : A.Within (b.zone s)) (hb : B.Within (b.zone t)) :
    Commute A B := ha.commute hb (fun _ hx _ hy => b.commute d hx hy)

lemma send_amp_commute {i j} (h : i ≠ j) (A : Amp (X i)) (B : Amp (X j)) :
    Commute (A.push (b.send i)) (B.push (b.send j)) :=
  b.amp_commute disjoint_compl_right (b.send_within (s := {i}) rfl A)
    (b.send_within (s := {i}ᶜ) h.symm B)

/-- Restricted-product standard average supported on s. -/
def pad (s : Set ι) : Amp G := Amp.sub (b.patch s)

lemma avg_pad (s) : (b.pad s).Avg (b.patch s) := avg_sub (b.compact_patch s)

lemma pad_within (s) : (b.pad s).Within (b.zone s) :=
  (b.avg_pad s).within.mono (b.patch_le_zone _)

@[simp] lemma pad_empty : b.pad ∅ = 1 := by simp [pad]
@[simp] lemma pad_star (s) : star (b.pad s) = b.pad s := (b.avg_pad s).star_eq

lemma pad_singleton (i) [IsTopologicalGroup (X i)] :
    b.pad {i} = (Amp.sub (b.std i)).push (b.send i) := by
  rw [pad, patch_singleton, sub_push_map (b.compact_std i) (b.continuous_send i)]

lemma pad_union (s t) : b.pad (s ∪ t) = b.pad s * b.pad t := by
  apply (b.avg_pad _).factor (b.avg_pad _) (b.avg_pad _)
    (b.patch_mono Set.subset_union_left) (b.patch_mono Set.subset_union_right)
  intro x hx
  refine ⟨_, ?_, _, ?_, b.clip_mul_compl s x⟩
  · exact b.patch_mono Set.inter_subset_left (b.clip_patch _ hx)
  · exact b.patch_mono (fun _ h => h.2.resolve_left h.1) (b.clip_patch _ hx)

lemma push_clip_pad (s t) : (b.pad t).push (b.clip s) = b.pad (s ∩ t) := by
  rw [pad, sub_push_map (b.compact_patch _) (b.continuous_clip _), map_clip_patch, pad]

lemma converges_pad {α : Type*} {l : Filter α} {S : α → Set ι}
    (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s) :
    Converges l (fun a => b.pad (S a)) (b.pad s) := by
  simpa [push_clip_pad] using b.converges_clip (b.pad Set.univ) h

lemma converges_finite_pad (s : Set ι) :
    Converges atTop (fun t : Finset ι => b.pad (s ∩ t)) (b.pad s) :=
  b.converges_pad (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => ⟨fun e => e.1,fun e => ⟨e,h (Finset.mem_singleton_self i)⟩⟩)

lemma pad_induct {P : Amp G → Prop}
    (unit : P 1) (loc : ∀ i ∈ s, P (b.pad {i}))
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : ∀ (u : Finset ι → Amp G) A,
      Converges atTop u A → (∀ t, P (u t)) → P A) : P (b.pad s) := by
  refine closed _ _ (b.converges_finite_pad s) (fun t => ?_)
  classical
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i t _ ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Set.inter_union_distrib_left, pad_union]
    refine mul _ _ ?_ ih
    by_cases h : i ∈ s
    · rw [Set.inter_eq_right.mpr (by simpa)]
      exact loc i h
    · have : s ∩ {i} = ∅ := by rw [Set.inter_comm, Set.singleton_inter_of_notMem h]
      simpa [this]

lemma pad_commute_of_singleton {A : Amp G}
    (h : ∀ i ∈ s, Commute (b.pad {i}) A) : Commute (b.pad s) A :=
  b.pad_induct (P := (Commute · A)) (Commute.one_left _) h (fun _ _ => Commute.mul_left)
    (fun _ _ c a => c.commute (Eventually.of_forall a))

end OAI.NumberTheory.RankCircuits.LT.Bank
