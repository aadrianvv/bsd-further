/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-! # Transporting tensors of arbitrary arity across ultraproduct links -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

open Ob Finset

variable {I : Type*} [Small.{1} I] [UPTheory] {U : Ultrafilter I}
variable {C : I → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Reg]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable {D : Sheet} [D.Tensor] {F : (UP U C).Map D} [F.Sym]
variable {ι κ ν : Type*}

@[simp, wt] theorem src_list_ten (l : List ι) (x : ι → F.UPLink) :
    (l.ten x).src = fun i => l.ten fun j => (x j).src i := by
  induction l <;> simp [*]

@[simp, wt] theorem src_ten (s : Finset ι) (x : ι → F.UPLink) :
    (s.ten x).src = fun i => s.ten fun j => (x j).src i :=
  src_list_ten ..

@[simp, wt] theorem tgt_list_ten (l : List ι) (x : ι → F.UPLink) :
    (l.ten x).tgt = l.ten fun j => (x j).tgt := by
  induction l <;> simp [*]

@[simp, wt] theorem tgt_ten (s : Finset ι) (x : ι → F.UPLink) :
    (s.ten x).tgt = s.ten fun j => (x j).tgt :=
  tgt_list_ten ..

variable {l k : List ι} {s : Finset ι} {x y : ι → F.UPLink}
variable {f : ∀ i, ι → (C i).Arr} {a : ι → D.Arr}

section
variable [D.Rectangle] [F.PP] [F.Rect] {A : ∀ i, ι → (C i).Cut} {B : ι → D.Cut}

end

variable (x y)

theorem exists_arr_route {b : D.Arr} (r : Route (fun j => (x j).tgt) l k b) :
    ∃ f, (l.ten x).Arr (k.ten x) f b ∧
      ∀ i, Route (fun j => (x j).src i) l k (f i) := by
  induction r with
  | id l =>
    have h := Arr.id (l.ten x)
    rw [src_list_ten, tgt_list_ten] at h
    exact ⟨_, h, fun i => .id l⟩
  | swap l k =>
    have h := Arr.swap (l.ten x) (k.ten x)
    simp only [src_list_ten, tgt_list_ten] at h
    rw [List.ten_append, List.ten_append]
    exact ⟨_, h, fun i => .swap l k⟩
  | mul _ _ ih ik =>
    obtain ⟨f, hf, rf⟩ := ih
    obtain ⟨g, hg, rg⟩ := ik
    rw [List.ten_append, List.ten_append]
    exact ⟨_, hf.mul hg, fun i => (rf i).mul (rg i)⟩
  | comp _ _ ih ik =>
    obtain ⟨f, hf, rf⟩ := ih
    obtain ⟨g, hg, rg⟩ := ik
    exact ⟨_, hf.comp hg, fun i => (rf i).comp (rg i)⟩

theorem Arr.weave (p : l.Perm k) (nd : l.Nodup) :
    (l.ten x).Arr (k.ten x) (fun i => weave (fun j => (x j).src i) l k)
      (weave (fun j => (x j).tgt) l k) := by
  obtain ⟨f, hf, rf⟩ := exists_arr_route x (route_weave _ p nd)
  rw [funext (fun i => (rf i).weave_eq nd)]
  exact hf

theorem Arr.interchange (a b c d : F.UPLink) :
    (a*b*(c*d)).Arr (a*c*(b*d))
      (fun i => interchange (a.src i) (b.src i) (c.src i) (d.src i))
      (interchange a.tgt b.tgt c.tgt d.tgt) := by
  rw [← mul_assoc, mul_assoc a, ← mul_assoc (a*c), mul_assoc a c]
  exact ((Arr.id a).mul (Arr.swap b c)).mul (Arr.id d)

variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ k, Fintype (τ k)]

theorem Arr.reTen (e : κ ≃ ι) :
    (univ.ten x).Arr (univ.ten fun k => x (e k))
      (fun i => reTen (fun j => (x j).src i) e)
      (reTen (fun j => (x j).tgt) e) := by
  simpa [Ob.reTen] using Arr.weave x (perm_reTen e) (nodup_toList _)

theorem Arr.splitTen (e : κ ⊕ ν ≃ ι) :
    (univ.ten x).Arr
      (univ.ten (fun k => x (e (.inl k))) * univ.ten (fun i => x (e (.inr i))))
      (fun i => splitTen (fun j => (x j).src i) e)
      (splitTen (fun j => (x j).tgt) e) := by
  simpa [Ob.splitTen] using Arr.weave x (perm_splitTen e) (nodup_toList _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
