/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Tensor products with packs

Tenfold closure of witness predicates, and permutation coherence.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Finset

universe u
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh}
variable {I : Type*} {l : List I} {s : Finset I}

omit [UPTheory] in
private lemma ten_map {A B : Type*} [Monoid A] [Monoid B] (f : A → B)
    (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b) (l : List I) (a : I → A) :
    f (l.ten a) = l.ten (fun i => f (a i)) := by
  induction l <;> simp [*]

section
variable [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D}
variable (l s) (P : I → Pack F L)

lemma tgt_list_ten : (l.ten P).tgt = l.ten (fun i => (P i).tgt) :=
  ten_map tgt rfl (fun _ _ => rfl) _ _

lemma tgt_ten : (s.ten P).tgt = s.ten (fun i => (P i).tgt) :=
  tgt_list_ten s.toList P

end

variable [Theory.{u}] [FreeUl U] [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}

lemma base_list_ten (l : List I) (P : I → Pack F L) :
    (l.ten P).base = l.ten (fun i => (P i).base) :=
  ten_map base base_one base_mul _ _

lemma base_ten (s : Finset I) (P : I → Pack F L) :
    (s.ten P).base = s.ten (fun i => (P i).base) :=
  base_list_ten s.toList P


variable {P Q : I → Pack F L}
variable {f : I → D.G.Arr} {a : I → D.C.Arr}
variable {x : I → D.G.Cut} {c : I → D.G.Slice}

lemma Same.list_ten (h : ∀ i ∈ l, (P i).Same (Q i)) :
    (l.ten P).Same (l.ten Q) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .refl _
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Same.ten (h : ∀ i ∈ s, (P i).Same (Q i)) :
    (s.ten P).Same (s.ten Q) :=
  Same.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Same.ten_univ [Fintype I] (h : ∀ i, (P i).Same (Q i)) :
    (univ.ten P).Same (univ.ten Q) :=
  Same.ten fun i _ => h i

lemma NL.list_ten (h : ∀ i ∈ l, (P i).NL) :
    (l.ten P).NL := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma NL.ten (h : ∀ i ∈ s, (P i).NL) :
    (s.ten P).NL :=
  NL.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma NL.ten_univ [Fintype I] (h : ∀ i, (P i).NL) :
    (univ.ten P).NL :=
  NL.ten fun i _ => h i

lemma Graph.list_ten (h : ∀ i ∈ l, (P i).Graph (Q i) (f i)) :
    (l.ten P).Graph (l.ten Q) (l.ten f) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Graph.ten (h : ∀ i ∈ s, (P i).Graph (Q i) (f i)) :
    (s.ten P).Graph (s.ten Q) (s.ten f) :=
  Graph.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Graph.ten_univ [Fintype I] (h : ∀ i, (P i).Graph (Q i) (f i)) :
    (univ.ten P).Graph (univ.ten Q) (univ.ten f) :=
  Graph.ten fun i _ => h i


variable (P)

section

lemma Isom.route {l k : List I} {g} (h : Route (fun i => (P i).base) l k g) :
    (l.ten P).Isom (k.ten P) g := by
  induction h with
  | id l =>
    rw [← base_list_ten]
    exact Isom.id _
  | swap l k =>
    rw [List.ten_append, List.ten_append, ← base_list_ten, ← base_list_ten]
    exact Isom.swap ..
  | mul _ _ ih jh =>
    simp only [List.ten_append]
    exact ih.mul jh
  | comp _ _ ih jh =>
    exact ih.comp jh


variable {P} {X : I → D.G.Ob} (hx : ∀ i, (P i).base = X i)
include hx

lemma Isom.route_of {l k : List I} {g} (h : Route X l k g) :
    (l.ten P).Isom (k.ten P) g :=
  Isom.route P (h.congr fun i _ => (hx i).symm)

variable [Fintype I] {J K : Type*} [Fintype J] [Fintype K]

lemma Isom.reTen (e : J ≃ I) :
    (univ.ten P).Isom (univ.ten (fun j => P (e j))) (Ob.reTen X e) := by
  simpa using route_of hx (Ob.route_reTen X e)

lemma Isom.splitTen (e : J ⊕ K ≃ I) :
    (univ.ten P).Isom
      (univ.ten (fun j => P (e (.inl j))) * univ.ten (fun k => P (e (.inr k))))
      (Ob.splitTen X e) := by
  simpa using route_of hx (Ob.route_splitTen X e)

lemma Isom.groupTen (e : J × K ≃ I) :
    (univ.ten P).Isom (univ.ten (fun j => univ.ten (fun k => P (e (j,k)))))
      (Ob.groupTen X e) := by
  simpa using route_of hx (Ob.route_groupTen X e)

end
end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
