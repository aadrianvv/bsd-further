/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Zip

/-!
# Tensor products of Weaves
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*}

variable [C.Tensor]

@[simp] theorem one_obj (s) : (1 : C.Weave ι).obj s = 1 := rfl
@[simp] theorem one_unit : (1 : C.Weave ι).unit = 1 := rfl
@[simp] theorem one_mul_map (s t) : (1 : C.Weave ι).mul s t = 1 := rfl

@[simp, wt] theorem mul_obj (S T : C.Weave ι) (s) :
    (S*T).obj s = S.obj s * T.obj s := rfl
@[simp] theorem mul_unit (S T : C.Weave ι) :
    (S*T).unit = S.unit * T.unit := rfl

theorem mul_mul_map (S T : C.Weave ι) (s t) :
    (S*T).mul s t = S.mul s t * T.mul s t ⊚
      interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t) := rfl

@[simp] theorem one_group (p : κ → Finset ι) :
    (1 : C.Weave ι).group p = 1 := rfl

namespace Good

variable {S T U : C.Weave ι}

omit [C.Tensor] in
private theorem ident (X : C.Ob) : X.id :ₒ X ⟶ X := by wt

@[wt] theorem mul (hs : S.Good) (ht : T.Good) : (S*T).Good where
  unit_on := by rw [Weave.mul_unit]; wt
  mul_on _ _ := by rw [mul_mul_map]; wt
  unit_iso := by rw [Weave.mul_unit]; wt
  mul_iso _ := by rw [mul_mul_map]; wt
  comm d := by
    rwₒ [mul_mul_map, mul_mul_map, mul_obj, mul_obj, comp_assoc, interchange_swap_rows,
      ← comp_assoc, ← comp_mul_comp, hs.comm d, ht.comm d]
  unit_mul _ := by
    rwₒ [mul_mul_map, Weave.mul_unit, mul_obj, id_mul, comp_assoc,
      interchange_nat_on hs.unit_on ht.unit_on (ident _) (ident _),
      interchange_one_left, one_mul, comp_id, ← comp_mul_comp, hs.unit_mul, ht.unit_mul]
  assoc {inst s t u} d e h := by
    simp only [mul_mul_map, mul_obj]
    rwₒ [comp_mul_id, id_mul_comp, ← comp_assoc, comp_assoc (_ * _ : C.Arr)]

    nth_rw 1 [id_mul]
    rwₒ [interchange_nat_on (hs.mul_on s t) (ht.mul_on s t) (ident _) (ident _),
      ← comp_assoc, ← comp_mul_comp, comp_assoc,
      hs.assoc d e h, ht.assoc d e h, interchange_three_rows]
    symm
    rw [← comp_assoc, comp_assoc (_ * _ : C.Arr)]
    nth_rw 1 [id_mul]
    rwₒ [interchange_nat_on (ident _) (ident _) (hs.mul_on t u) (ht.mul_on t u),
      ← comp_assoc, ← comp_mul_comp, comp_assoc]

end Good

variable {S T U V : C.Weave ι}

theorem Hom.tensor (hs : S.Good) (ht : T.Good) (hu : U.Good) (hv : V.Good)
    {F G : Finset ι → C.Arr} (hf : S.Hom U F) (hg : T.Hom V G) :
    (S*T).Hom (U*V) (fun s => F s * G s) where
  typed s := (hf.typed s).mul (hg.typed s)
  unit := by
    have := hf.typed
    have := hg.typed
    rwₒ [mul_unit, mul_unit, ← comp_mul_comp, hf.unit, hg.unit]
  mul d := by
    have := hf.typed
    have := hg.typed
    rwₒ [mul_mul_map, mul_mul_map, ← comp_assoc, ← comp_mul_comp, hf.mul d, hg.mul d,
      comp_mul_comp, comp_assoc, ← interchange_nat_on (hf.typed _) (hg.typed _)
        (hf.typed _) (hg.typed _), ← comp_assoc]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
