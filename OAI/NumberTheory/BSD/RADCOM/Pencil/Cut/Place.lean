/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Place reduction
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {W : Coh} {F G H : Pen T W.C}
variable {a : HMat ℕ → W.C.Arr} {D : Set (HMat ℕ)}
variable (v : W.Place) (t : ℝ)

section
variable (F)

@[simp] lemma twist_supp : (F.twist v t).supp = F.supp := rfl
@[simp] lemma twist_dom : (F.twist v t).dom = F.dom := rfl
@[simp, wt] lemma twist_obj (u) : (F.twist v t).obj u = v.shift t (F.obj u) := rfl
@[simp] lemma twist_map (u w s) : (F.twist v t).map u w s = v.shiftArr t (F.map u w s) := rfl

end

@[simp] lemma gen_twist [W.Strict] (F : Pen T W.C) : (F.twist v t).gen = F.gen := by
  apply Pen.ext
  · rfl
  · rfl
  · intros; exact v.eta_shift ..
  · intros; exact v.eta_shiftArr ..

/-! ## Reduction -/

section
variable (F)

@[simp] lemma red_supp : (F.red v t).supp = F.supp := rfl
@[simp] lemma red_dom : (F.red v t).dom = F.dom := rfl
@[simp, wt] lemma red_obj (u) : (F.red v t).obj u = v.red t (F.obj u) := rfl
@[simp] lemma red_map (u w s) : (F.red v t).map u w s = v.redArr t (F.map u w s) := rfl

end

lemma Act.red (hf : F.Act) : (F.red v t).Act := hf.tensL _

lemma Linear.red [W.C.Linear KB] [W.C.Compatible KB] (hf : F.Linear) :
    (F.red v t).Linear := hf.tensL _

lemma EqOn.red (he : F.EqOn G D) : (F.red v t).EqOn (G.red v t) D :=
  he.push (v.tape t).tensorLeft

lemma HomOn.red (ha : F.HomOn G a D) :
    (F.red v t).HomOn (G.red v t) (fun u => v.redArr t (a u)) D :=
  ha.pushT (v.tape t).tensorLeft

lemma IsoOn.red (ha : F.IsoOn G a D) :
    (F.red v t).IsoOn (G.red v t) (fun u => v.redArr t (a u)) D :=
  ha.pushT (v.tape t).tensorLeft

lemma Hom.red (ha : F.Hom G a) :
    (F.red v t).Hom (G.red v t) (fun u => v.redArr t (a u)) :=
  ha.pushT (v.tape t).tensorLeft

lemma Iso.red (ha : F.Iso G a) :
    (F.red v t).Iso (G.red v t) (fun u => v.redArr t (a u)) :=
  ha.pushT (v.tape t).tensorLeft

lemma Bun.all_flat (hb : F.Bun) : F.All Ob.Flat :=
  fun _ hu => (hb hu).flat

lemma Ex.red (hf : F.Ex) (hb : F.Bun) : (F.red v t).Ex :=
  hf.tensL_of_flat_tgt hb.all_flat _

lemma RawEx.red (hf : F.RawEx) (hb : F.Bun) : (F.red v t).RawEx :=
  hf.tensL_of_flat_tgt hb.all_flat _

variable [W.Strict]

lemma red_isLocal (F : Pen T W.C) {t} (p : 0 ≤ t) :
    (F.red v t).IsLocal W.charge.loc :=
  fun _ _ => (v.tor_red p _).strict

/-! ## Specialization -/

variable {X : HMat ℕ → W.G.Cut}

@[expose] def DomCut (F : Pen T W.C) (v : W.Place) (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ ⦃u⦄, u ∈ F.dom → v.Dom (F.obj u) (X u)

omit [W.Strict] in
lemma RegCut.domCut (hx : F.RegCut X) : F.DomCut v X :=
  fun _ hu => (hx hu).dom v

variable {v}

omit [W.Strict] in
lemma Stable.domCut (hx : F.gen.Stable X) (hb : F.Bun) (he : v.Extended) : F.DomCut v X :=
  fun _ hu => he.dom ⟨hb hu,hx.le hu⟩

variable {h : ℝ}

lemma Stable.spec (hx : F.gen.Stable X) (hd : F.DomCut v X) (p : 0 ≤ h) :
    (F.red v h).Stable (F.spec v h X) where
  le hu := (hd hu).spec_le p
  action hu hw hs := (hd hu).map_spec p (hd hw) (F.map_on ..) (hx.action hu hw hs)

/-! ## Product compatibility -/

variable (v)

lemma Joint.red_left (hj : H.Joint F G) :
    (H.red v t).Joint (F.red v t) G where
  supp := hj.supp
  disjoint := hj.disjoint
  mem hu hw := hj.mem hu hw
  obj hu hw := by
    rw [red_obj, hj.obj hu hw]
    exact v.red_mul ..
  map hu hu' hw hw' hs ht := by
    rw [red_map, hj.map hu hu' hw hw' hs ht]
    exact v.redArr_mul ..

lemma Product.red_left (hj : H.Product F G) :
    (H.red v t).Product (F.red v t) G :=
  ⟨hj.toJoint.red_left v t, hj.dom⟩

lemma Joint.red (hj : H.Joint F G) :
    (H.red v t).Joint (F.red v t) (G.red v t) where
  supp := hj.supp
  disjoint := hj.disjoint
  mem hu hw := hj.mem hu hw
  obj hu hw := by
    rw [red_obj, hj.obj hu hw]
    exact (v.red_mul_red ..).symm
  map hu hu' hw hw' hs ht := by
    rw [red_map, hj.map hu hu' hw hw' hs ht]
    exact (v.redArr_mul_redArr ..).symm

lemma Product.red (hj : H.Product F G) :
    (H.red v t).Product (F.red v t) (G.red v t) :=
  ⟨hj.toJoint.red v t, hj.dom⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
