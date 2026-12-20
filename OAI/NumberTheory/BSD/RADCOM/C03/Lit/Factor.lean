/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Glue
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Descend

/-! # Local factorization criteria

Descent from the algebraic closure and gluing. Finite places.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat
open Filter Budget

variable {p : Nat.Primes} {S : Zone (some p)} {h : ℝ}
variable {ι : Type*} {s : Finset ι}

/-- Glue local matrix solutions when the error commutes with descent. -/
lemma solve {X Y : ι → Mold} {Z T : Mold} {c : ι → ℝ} {d : ℝ} {F : NF}
    {err : (∀ i, (X i).Mat (Y i)) → Z.Mat T}
    (hs : S.Over F) (hh : 0 ≤ h)
    (shape : ∀ i ∈ s, (X i).Good F ∧ (Y i).Good F ∧ (X i).grade = (Y i).grade)
    (target : Z.Good F ∧ T.Good F ∧ Z.grade = T.grade)
    (aff : ∀ (P : Press F) A, P.down (err A) ≈ₘ err (fun i => P.down (A i)))
    (bound : ∀ v ∈ S, ∀ A B, (∀ i ∈ s, Low v (c i - h) (entries (B i - A i))) →
      Low v d (entries (err A - err B)))
    (exists_sol : ∀ v ∈ S, ∃ A, (∀ i ∈ s, Low v (c i) (entries (A i))) ∧
      Low v d (entries (err A))) :
    ∃ A, (∀ i ∈ s, (A i).Local S (c i)) ∧
      ∀ v ∈ S, Low v d (entries (err A)) := by
  refine glue_forall (P := fun v A => Low v d (entries (err A))) hs hh
    (fun i hi => (shape i hi).1.mono le_top) (fun i hi => (shape i hi).2.1.mono le_top)
    (fun i hi => (shape i hi).2.2) ?_ ?_
  · intro v hv
    obtain ⟨A,low,ok⟩ := exists_sol v hv
    have low' : ∀ᶠ P in Press.system F v,
        ∀ i ∈ s, (P.down (A i)).Local (v.restr F).zone (c i) := by
      rw [eventually_all_finset]
      intro i hi
      obtain ⟨hx,hy,e⟩ := shape i hi
      exact Press.down_local hx hy e (low i hi)
    obtain ⟨P,l,o⟩ := (low'.and (Press.down_local target.1 target.2.1 target.2.2 ok)).exists
    exact ⟨_,l,fun w hw => (o.congr (aff P A)).low w hw⟩
  · intro v hv A B ok dist
    simpa using ent_sub ok (bound v hv A B dist)

variable {X Y : Mold} {Z : ι → Mold} {B : X.Mat Y} {c : ℝ}

lemma sum_same {f g : ι → X.Mat Y} (h : ∀ i ∈ s, f i ≈ₘ g i) :
    ∑ i ∈ s, f i ≈ₘ ∑ i ∈ s, g i := by
  filter_upwards [(eventually_all_finset s).mpr h] with D h
  simpa only [Finset.sum_apply] using Finset.sum_congr rfl h

/-- Factorization through a family on the target side. -/
lemma factor_right {A : ∀ i, (Z i).Mat Y} (hh : 0 ≤ h)
    (ha : ∀ i ∈ s, (A i).Local S c) (hb : B.Local S c)
    (pv : ∀ v ∈ S, ∃ C : ∀ i, X.Mat (Z i), (∀ i ∈ s, Low v 0 (entries (C i))) ∧
      Low v (c-h) (entries (B - ∑ i ∈ s, A i ⊚ₘ C i))) :
    ∃ C : ∀ i, X.Mat (Z i), (∀ i ∈ s, (C i).Local S 0) ∧
      ∀ v ∈ S, Low v (c-h) (entries (B - ∑ i ∈ s, A i ⊚ₘ C i)) := by
  obtain ⟨F,hs,gb,ga⟩ := (S.over_all.eventually.and (hb.toGood.eventually.and
    ((eventually_all_finset s).mpr (fun i hi => (ha i hi).toGood.eventually)))).exists
  refine solve (err := fun C => B - ∑ i ∈ s, A i ⊚ₘ C i) hs hh
    (fun i hi => ⟨gb.src,(ga i hi).src,gb.grade.trans (ga i hi).grade.symm⟩)
    ⟨gb.src,gb.tgt,gb.grade⟩ ?_ ?_ pv
  · intro P C
    rw [map_sub,map_sum]
    exact (P.down_fix gb).sub (sum_same fun i hi => P.down_left (ga i hi) _)
  · intro v hv C C' l
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    apply ent_sum
    intro i hi
    rw [← comp_sub]
    simpa only [← add_sub_assoc, add_zero] using ent_comp ((ha i hi).low v hv) (l i hi) (ha i hi).src

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat
