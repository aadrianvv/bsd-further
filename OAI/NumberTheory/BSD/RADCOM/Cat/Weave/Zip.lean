/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Group
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Assembly

/-!
# Assembling Homs from singleton arrows
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*} [C.Tensor]
variable {S T U : C.Weave ι}

noncomputable section

private def joinArr (S T : C.Weave ι) (s t : Finset ι) (a b : C.Arr) : C.Arr :=
  T.mul s t ⊚ a * b ⊚ (S.mul s t).inv

private theorem joinArr_on (hs : S.Good) (ht : T.Good) [DecidableEq ι]
    (s t : Finset ι) (a b : C.Arr) :
    (joinArr S T s t a b :ₒ S.obj (s ∪ t) ⟶ T.obj (s ∪ t)) := by
  unfold joinArr
  wt

private theorem joinArr_mul (hs : S.Good)
    {s t} (d : Disjoint s t)
    {a b : C.Arr} (ha : a :ₒ S.obj s ⟶ T.obj s) (hb : b :ₒ S.obj t ⟶ T.obj t) :
    joinArr S T s t a b ⊚ S.mul s t = T.mul s t ⊚ a*b := by
  unfold joinArr
  rwₒ [comp_assoc, comp_assoc, Iso.inv_comp, comp_id]

private theorem joinArr_assoc (hs : S.Good) (ht : T.Good)
    {s t u} {a b c : C.Arr}
    (d : Disjoint s t) (e : Disjoint s u) (p : Disjoint t u)
    (ha : a :ₒ S.obj s ⟶ T.obj s)
    (hb : b :ₒ S.obj t ⟶ T.obj t)
    (hc : c :ₒ S.obj u ⟶ T.obj u) :
    joinArr S T (s ∪ t) u (joinArr S T s t a b) c =
      joinArr S T s (t ∪ u) a (joinArr S T t u b c) := by
  have d' := disjoint_union_left.mpr ⟨e, p⟩
  have e' := disjoint_union_right.mpr ⟨d, e⟩
  have := joinArr_on hs ht
  have := union_assoc s t u
  have ep : (S.mul (s ∪ t) u ⊚ S.mul s t * (S.obj u).id).Epi := by wt
  apply ep.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, joinArr_mul hs d', comp_assoc, ← comp_mul_comp,
    joinArr_mul hs d, comp_id]
  have lhs : (T.mul s t ⊚ a * b) * c =
      T.mul s t * (T.obj u).id ⊚ a*b*c := by rwₒ [← comp_mul_comp, id_comp]
  rw [lhs, ← comp_assoc, ht.assoc d e p]
  symm
  rwₒ [hs.assoc d e p, ← comp_assoc, joinArr_mul hs e', comp_assoc, ← comp_mul_comp,
    joinArr_mul hs p, comp_id]
  symm
  rwₒ [comp_assoc, mul_assoc a, ← comp_mul_comp, id_comp]

private def arrAssembly (hs : S.Good) (ht : T.Good) : OAI.NumberTheory.BSD.RADCOM.WeaveAux.Assembly ι C.Arr where
  good s a := a :ₒ S.obj s ⟶ T.obj s
  unit := T.unit ⊚ S.unit.inv
  mul := joinArr S T
  unit_good := by wt
  mul_good _ _ _ := joinArr_on hs ht ..
  assoc := joinArr_assoc hs ht
  comm {s t a b} d ha hb := by
    have := joinArr_on hs ht
    have := union_comm s t
    apply (hs.mul_iso d).epi.cancel (by wt) (by wt)
    rwₒ [joinArr_mul hs d, ← ht.comm d, comp_assoc, swap_nat_on ha hb, ← comp_assoc,
      ← joinArr_mul hs d.symm, comp_assoc, hs.comm d]
  unit_mul {s a} ha := by
    have := joinArr_on hs ht
    have := empty_union s
    have ha' : T.unit * a = T.unit * (T.obj s).id ⊚ a := by
      have h := comp_mul_comp (g := 1) (f := T.unit) (h := (T.obj s).id) (k := a)
        (by wt) (by wt)
      rwₒ [comp_one, id_comp, one_mul] at h
      exact h
    rwₒ [← comp_id (X := S.obj s) (f := joinArr ..), ← hs.unit_mul, ← comp_assoc,
      joinArr_mul hs (disjoint_empty_left s), comp_assoc, ← comp_mul_comp, comp_id,
      comp_assoc, Iso.inv_comp, comp_id, ha', ← comp_assoc, ht.unit_mul, id_comp]

private theorem exists_hom (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) :
    ∃ F, S.Hom T F ∧ ∀ i, (f i :ₒ S.obj {i} ⟶ T.obj {i}) → F {i} = f i := by
  obtain ⟨F, h, u, s, m⟩ := (arrAssembly hs ht).assemble
    (fun i => (T.obj {i}).id ⊚ f i ⊚ (S.obj {i}).id)
    (fun i => show (_ :ₒ S.obj {i} ⟶ T.obj {i}) by wt)
  refine ⟨F,⟨h,?_,?_⟩,?_⟩
  · change F ∅ = T.unit ⊚ S.unit.inv at u
    rwₒ [u, comp_assoc, Iso.inv_comp, comp_id]
  · intro dec
    cases Subsingleton.elim (Classical.typeDecidableEq ι) dec
    intro a b d
    refine (congrArg (· ⊚ S.mul a b) (m d)).trans ?_
    exact joinArr_mul hs d (h a) (h b)
  · intro i hi
    rwₒ [s, comp_id, id_comp]

end
public section
namespace Good

theorem hom_zip (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) :
    S.Hom T (S.zip T f) := by
  rw [zip, dite_eq_left (exists_hom hs ht f)]
  exact (exists_hom hs ht f).choose_spec.1

theorem zip_on (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) (s) :
    S.zip T f s :ₒ S.obj s ⟶ T.obj s :=
  (hs.hom_zip ht f).typed s

theorem zip_singleton (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) {i : ι}
    (hi : f i :ₒ S.obj {i} ⟶ T.obj {i}) : S.zip T f {i} = f i := by
  rw [zip, dite_eq_left (exists_hom hs ht f)]
  exact (exists_hom hs ht f).choose_spec.2 i hi

end Good

theorem Hom.eq_zip {F : Finset ι → C.Arr} (h : S.Hom T F)
    (hs : S.Good) (ht : T.Good) {f : ι → C.Arr} {s : Finset ι}
    (e : ∀ i ∈ s, F {i} = f i) :
    F s = S.zip T f s := by
  apply h.eq (hs.hom_zip ht f) hs
  intro i hi
  rw [hs.zip_singleton ht f (by rw [← e i hi]; exact h.typed _), e i hi]

namespace Good

variable {f g : ι → C.Arr} {s : Finset ι}

theorem zip_id_of (hs : S.Good) (hf : ∀ i ∈ s, f i = (S.obj {i}).id) :
    S.zip S f s = (S.obj s).id :=
  (hs.hom_id.eq_zip hs hs (fun i hi => (hf i hi).symm)).symm

theorem zip_iso (hs : S.Good) (ht : T.Good)
    (hf : ∀ i ∈ s, f i :ₒ S.obj {i} ⟶ T.obj {i})
    (h : ∀ i ∈ s, (f i).Iso) :
    (S.zip T f s).Iso := by
  apply (hs.hom_zip ht f).iso hs ht
  intro i hi
  rw [hs.zip_singleton ht f (hf i hi)]
  exact h i hi

open scoped Function

end Good
end
end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
