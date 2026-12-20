/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.MRP.PackAPI
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Amplifying arrows between packs

`P.grow R Q i j` amplifies an arrow from P to R at pair (i,j),
by Q. `ampArr` applies this to an array of endomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Pack
open OAI.NumberTheory.HeckeWeil.AR Sheet Sheet.Arr Sheet.Ob Sheet.Cut

universe u
variable {C : Sheet} [C.Tensor] {I J : Type u}
variable (P R S Q : Pack C I J) (i : I) (j : J)

def grow (f : C.Arr) : C.Arr :=
  R.link Q i j ⊚ f * (Q.obj i j).id ⊚ P.unlink Q i j

theorem ampArr_eq (x : I → J → C.Arr) (i : I) (j : J) :
    P.ampArr Q x i j = P.grow P Q i j (x i j) := rfl

attribute [wt] ampArr_eq

@[simp, wt] theorem src_grow (f : C.Arr) :
    (P.grow R Q i j f).src = (P*Q).obj i j := by simp [grow]

@[simp, wt] theorem tgt_grow (f : C.Arr) :
    (P.grow R Q i j f).tgt = (R*Q).obj i j := by simp [grow]

theorem grow_on (f : C.Arr) :
    P.grow R Q i j f :ₒ (P*Q).obj i j ⟶ (R*Q).obj i j := by wt

theorem grow_id :
    P.grow P Q i j (P.obj i j).id = ((P*Q).obj i j).id := by
  rwₒ [grow, ← id_mul, id_comp, link_unlink]

theorem grow_zero (X Y : C.Ob) :
    P.grow R Q i j (X.zero Y) = ((P*Q).obj i j).zero ((R*Q).obj i j) := by
  rw [grow, zero_mul_arr, zero_comp, comp_zero, src_unlink, tgt_link]

variable {f g : C.Arr}

theorem grow_add (h : f.Par g) :
    P.grow R Q i j (f + g) = P.grow R Q i j f + P.grow R Q i j g := by
  unfold grow
  rwₒ [add_mul_arr, add_comp, comp_add]

variable {P R S i j}

section
variable (hf : f :ₒ P.obj i j ⟶ R.obj i j)
include hf

theorem grow_link :
    P.grow R Q i j f ⊚ P.link Q i j = R.link Q i j ⊚ f * (Q.obj i j).id := by
  rwₒ [grow, comp_assoc, comp_assoc, unlink_link, comp_id]

theorem unlink_grow :
    R.unlink Q i j ⊚ P.grow R Q i j f = f * (Q.obj i j).id ⊚ P.unlink Q i j := by
  rwₒ [grow, ← comp_assoc, unlink_link, id_comp]

theorem grow_comp (hg : g :ₒ R.obj i j ⟶ S.obj i j) :
    P.grow S Q i j (g ⊚ f) = R.grow S Q i j g ⊚ P.grow R Q i j f := by
  rwₒ [grow, grow, comp_mul_id, comp_assoc, comp_assoc, comp_assoc, unlink_grow Q hf]

theorem grow_iso (h : f.Iso) : (P.grow R Q i j f).Iso := by unfold grow; wt

variable [C.Rectangle] {U : C.Cut}

theorem im_grow :
    (P.grow R Q i j f).im = (R.link Q i j).map (f.im * (Q.obj i j).full) := by
  rwₒ [grow, im_comp, (iso_unlink ..).epi.im_comp, im_mul, im_id]

theorem ker_grow [C.FlatRects] :
    (P.grow R Q i j f).ker = (P.link Q i j).map (f.ker * (Q.obj i j).full) := by
  rwₒ [grow, (iso_link ..).mono.ker_comp, ker_comp, ker_mul_id,
    ← inv_link, (iso_link ..).comap_inv]

end

theorem proj_grow (h : f.Proj (P.obj i j)) :
    (P.grow P Q i j f).Proj ((P*Q).obj i j) :=
  ⟨grow_on .., by rw [← grow_comp Q h.toOn h.toOn, h.idem]⟩

theorem projOn_grow [C.Rectangle] {U : I → J → C.Cut} (h : f.ProjOn (P.obj i j) (U i j)) :
    (P.grow P Q i j f).ProjOn ((P*Q).obj i j) (P.amp Q U i j) :=
  ⟨proj_grow Q h.toProj, by rw [im_grow Q h.toOn, h.im, amp]⟩

theorem grow_mul (hf : f :ₒ P.l i ⟶ R.l i) (hg : g :ₒ P.r j ⟶ R.r j) :
    P.grow R Q i j (f*g) = f * (Q.l i).id * (g * (Q.r j).id) := by
  apply (P.iso_link Q i j).epi.cancel (by wt) (by wt)
  rwₒ [grow_link Q, obj_eq, id_mul]
  exact link_nat P Q R Q i j hf hg (by wt) (by wt)

variable (P)
variable {x : I → J → C.Arr}

end OAI.NumberTheory.BSD.RADCOM.MRP.Pack
