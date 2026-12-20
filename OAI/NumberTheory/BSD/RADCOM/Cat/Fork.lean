/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Binary sum presentations

Like a `Stack` on two indices; explicit for 2×2 block matrix calculations.
See `ForkMat` for the matrix API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

@[ext] structure Fork (C : Sheet) where
  left : C.Ob
  right : C.Ob
  total : C.Ob
  i0 : C.Arr
  i1 : C.Arr
  p0 : C.Arr
  p1 : C.Arr
  on_i0 : i0 :ₒ left ⟶ total
  on_i1 : i1 :ₒ right ⟶ total
  on_p0 : p0 :ₒ total ⟶ left
  on_p1 : p1 :ₒ total ⟶ right
  p0_i0 : p0 ⊚ i0 = left.id
  p0_i1 : p0 ⊚ i1 = right.zero left
  p1_i0 : p1 ⊚ i0 = left.zero right
  p1_i1 : p1 ⊚ i1 = right.id
  sum : i0 ⊚ p0 + i1 ⊚ p1 = total.id

variable {C : Sheet}

@[simps]
def Ob.fork (X Y : C.Ob) : C.Fork where
  left := X
  right := Y
  total := X ⊞ Y
  i0 := X.inl Y
  i1 := X.inr Y
  p0 := X.fst Y
  p1 := X.snd Y
  on_i0 := by wt
  on_i1 := by wt
  on_p0 := by wt
  on_p1 := by wt
  p0_i0 := fst_inl ..
  p0_i1 := fst_inr ..
  p1_i0 := snd_inl ..
  p1_i1 := snd_inr ..
  sum := inl_fst_add_inr_snd ..

attribute [wt] Ob.fork_left Ob.fork_right Ob.fork_total

namespace Fork

variable (s : C.Fork) {x y z : C.El} {U V : C.Cut}

@[simp, wt] theorem src_i0 : s.i0.src = s.left := s.on_i0.src
@[simp, wt] theorem tgt_i0 : s.i0.tgt = s.total := s.on_i0.tgt
@[simp, wt] theorem src_p0 : s.p0.src = s.total := s.on_p0.src
@[simp, wt] theorem tgt_p0 : s.p0.tgt = s.left := s.on_p0.tgt
@[simp, wt] theorem src_i1 : s.i1.src = s.right := s.on_i1.src
@[simp, wt] theorem tgt_i1 : s.i1.tgt = s.total := s.on_i1.tgt
@[simp, wt] theorem src_p1 : s.p1.src = s.total := s.on_p1.src
@[simp, wt] theorem tgt_p1 : s.p1.tgt = s.right := s.on_p1.tgt

def zip (x y : C.El) : C.El := s.i0 x + s.i1 y

@[simp, wt] theorem zip_mem (x y : C.El) : s.zip x y ∈ s.total.full := by unfold zip; wt

attribute [simp] p0_i0 p0_i1 p1_i0 p1_i1

@[simp] theorem p0_i0_apply (x : C.El) : s.p0 (s.i0 x) = s.left.id x :=
  congr_apply s.p0_i0 x

@[simp] theorem p0_i1_apply (x : C.El) : s.p0 (s.i1 x) = 0 :=
  congr_apply s.p0_i1 x

@[simp] theorem p0_zip (x y : C.El) : s.p0 (s.zip x y) = s.left.id x := by simp [zip]

@[simp] theorem p1_i0_apply (x : C.El) : s.p1 (s.i0 x) = 0 :=
  congr_apply s.p1_i0 x

@[simp] theorem p1_i1_apply (x : C.El) : s.p1 (s.i1 x) = s.right.id x :=
  congr_apply s.p1_i1 x

@[simp] theorem p1_zip (x y : C.El) : s.p1 (s.zip x y) = s.right.id y := by simp [zip]

@[simp] theorem zip_p (z : C.El) : s.zip (s.p0 z) (s.p1 z) = s.total.id z := by
  rwₒ [← s.sum, add_apply, comp_apply, comp_apply, zip]

theorem unzip (hz : z ∈ s.total.full) : s.zip (s.p0 z) (s.p1 z) = z := by
  rw [zip_p, id_apply hz]

theorem exists_zip (hz : z ∈ s.total.full) :
    ∃ x ∈ s.left.full, ∃ y ∈ s.right.full, s.zip x y = z :=
  ⟨_, s.on_p0.apply_mem _, _, s.on_p1.apply_mem _, s.unzip hz⟩

@[simp] theorem zip_zero_left (y : C.El) : s.zip 0 y = s.i1 y := by simp [zip]
@[simp] theorem zip_zero_right (x : C.El) : s.zip x 0 = s.i0 x := by simp [zip]

theorem zip_add (x x' y y' : C.El) :
    s.zip (x + x') (y + y') = s.zip x y + s.zip x' y' := by
  simp only [zip, map_add]
  exact add_add_add_comm ..

theorem zip_neg (x y : C.El) : s.zip (-x) (-y) = -s.zip x y := by
  rw [zip, zip, map_neg, map_neg, neg_add]

def box (U V : C.Cut) : C.Cut := s.p0.comap U ⊓ s.p1.comap V

theorem mem_box : z ∈ s.box U V ↔ z ∈ s.total.full ∧ s.p0 z ∈ U ∧ s.p1 z ∈ V := by
  rw [box, Cut.mem_inf, mem_comap, mem_comap, and_and_and_comm, src_p0, src_p1, and_self]

@[wt] theorem box_le_full (U V : C.Cut) : s.box U V ≤ s.total.full :=
  fun _ h => (s.mem_box.mp h).1

theorem zip_mem_box_of_mem (hx : x ∈ U) (hy : y ∈ V) : s.zip x y ∈ s.box U V := by
  rw [mem_box, p0_zip, p1_zip]
  exact ⟨s.zip_mem .., id_mem_of_mem _ hx, id_mem_of_mem _ hy⟩

theorem zip_mem_box (hx : x ∈ s.left.full) (hy : y ∈ s.right.full) :
    s.zip x y ∈ s.box U V ↔ x ∈ U ∧ y ∈ V := by
  rw [mem_box, p0_zip, p1_zip, and_iff_right (s.zip_mem ..), id_apply hx, id_apply hy]

theorem box_eq (U V : C.Cut) : s.box U V = s.i0.map U ⊔ s.i1.map V := by
  ext z
  rw [Cut.mem_sup]
  constructor
  · intro h
    obtain ⟨hz, hx, hy⟩ := s.mem_box.mp h
    exact ⟨_, mem_map_of_mem _ hx, _, mem_map_of_mem _ hy, s.unzip hz⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact s.zip_mem_box_of_mem hx hy

@[simp] theorem box_bot : s.box ⊥ ⊥ = ⊥ := by simp [box_eq]
@[simp] theorem box_full : s.box s.left.full s.right.full = s.total.full := by simp [box]

theorem comap_i0_box (U V : C.Cut) :
    s.i0.comap (s.box U V) = U ⊓ s.left.full := by
  rwₒ [box, comap_inf, ← comap_comp, ← comap_comp, p0_i0, p1_i0,
    comap_id, comap_zero_arr, inf_eq_left.mpr inf_le_right]

@[simp, wt] theorem mono_i0 : s.i0.Mono :=
  mono_of_left_inv (g := s.p0) (by simp)

theorem im_i0 : s.i0.im = s.box s.left.full ⊥ := by
  simp [box_eq]

theorem ker_p1 : s.p1.ker = s.box s.left.full ⊥ := by
  rw [box, comap_bot]
  rwₒ [comap_full, src_p0, inf_eq_right.mpr (by wt)]

theorem map_p1_box (U V : C.Cut) :
    s.p1.map (s.box U V) = V ⊓ s.right.full := by
  simp [box_eq, map_sup, ← map_comp, map_id]

@[simp, wt] theorem epi_p1 : s.p1.Epi :=
  epi_of_right_inv (g := s.i1) (by simp)

theorem arr_ext {f g : C.Arr}
    (hf : f.src = s.total) (hg : g.src = s.total)
    (h : f ⊚ s.i0 = g ⊚ s.i0)
    (k : f ⊚ s.i1 = g ⊚ s.i1) : f = g := by
  rwₒ [← comp_id hf, ← comp_id hg, ← s.sum, comp_add, comp_add,
    ← comp_assoc f, ← comp_assoc f s.i1, h, k, comp_assoc, comp_assoc]

theorem arr_ext' {f g : C.Arr}
    (hf : f.tgt = s.total) (hg : g.tgt = s.total)
    (h : s.p0 ⊚ f = s.p0 ⊚ g)
    (k : s.p1 ⊚ f = s.p1 ⊚ g) : f = g := by
  rwₒ [← id_comp hf, ← id_comp hg, ← s.sum, add_comp, add_comp,
    comp_assoc, comp_assoc _ s.p1, h, k, comp_assoc, comp_assoc]

end Fork

end OAI.NumberTheory.BSD.RADCOM.Sheet
