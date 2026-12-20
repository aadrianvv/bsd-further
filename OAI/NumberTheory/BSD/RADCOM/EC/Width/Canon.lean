/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Const

/-!
# Canonical isomorphisms

On a pointed proper-connected space, any two isomorphic lines agreeing at
the base point have a unique isomorphism restricting to identity there.
Thus all compatibility diagrams commute.

* `L.Ready o`: line is pic-zero and zero at base point.
* `L.canon o`: the canonical trivialization (a unit section taking value 1),
  as raw function.
* `L.Rigid o s`: characterization of the above. Convenient to verify
  identity by building both sides with operations preserving this property.
* An isomorphism from L to M uses this API applied to M − L.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y Z : Space A} {ι : Type*}

namespace Space

@[simp] theorem id_comap (s : X.Fn) : Hom.comap (𝟙 X) s = s := rfl

theorem comp_comap (g : Z ⟶ Y) (f : Y ⟶ X) (s : X.Fn) :
    (g ≫ f).comap s = g.comap (f.comap s) := rfl

theorem extend_comap (φ : A →+* B) (f : Y ⟶ X) (s : X.Fn) :
    Y.extend φ (f.comap s) = (f.base φ).comap (X.extend φ s) := rfl

end Space

namespace Line

theorem base_pull (φ : A →+* B) (f : Y ⟶ X) (L : Line X) :
    (L.pull f).base φ = (L.base φ).pull (f.base φ) := rfl

theorem pull_sum (f : Y ⟶ X) (s : Finset ι) (L : ι → Line X) :
    (∑ i ∈ s, L i).pull f = ∑ i ∈ s, (L i).pull f := map_sum (pullAdd f) L s

theorem base_sum (φ : A →+* B) (s : Finset ι) (L : ι → Line X) :
    (∑ i ∈ s, L i).base φ = ∑ i ∈ s, (L i).base φ := map_sum (baseAdd φ) L s

structure Ready (L : Line X) (o : pt A ⟶ X) : Prop where
  pull_eq : L.pull o = 0
  pic_eq : L.pic = 0

structure Rigid (L : Line X) (o : pt A ⟶ X) (s : X.Fn) : Prop where
  mem : s ∈ L.sects
  isUnit : IsUnit s
  comap_eq : o.comap s = 1

variable {L M N : Line X} {o : pt A ⟶ X} {f : Y ⟶ X} {P Q : Line Y} {y : pt A ⟶ Y} {s t : X.Fn}

theorem one_mem_iff : 1 ∈ L.sects ↔ L = 0 := by
  refine ⟨fun h => ext fun t => Units.ext ?_, fun h => h.symm ▸ one_mem⟩
  simpa using (h t).symm

theorem ready_sub : (M-L).Ready o ↔ L.pull o = M.pull o ∧ L.pic = M.pic := by
  constructor
  · rintro ⟨h,k⟩
    rw [pull_sub, sub_eq_zero] at h
    rw [map_sub, sub_eq_zero] at k
    exact ⟨h.symm,k.symm⟩
  · rintro ⟨h,k⟩
    exact ⟨by rw [pull_sub,h,sub_self], by rw [map_sub,k,sub_self]⟩

namespace Rigid

theorem ready (h : L.Rigid o s) : L.Ready o := by
  refine ⟨one_mem_iff.mp ?_, pic_eq_zero.mpr ⟨_,h.mem,h.isUnit⟩⟩
  rw [← h.comap_eq]
  exact L.comap_mem o h.mem

theorem one : (0 : Line X).Rigid o 1 := ⟨one_mem,isUnit_one,map_one _⟩

theorem mul (hs : L.Rigid o s) (ht : M.Rigid o t) : (L+M).Rigid o (s*t) :=
  ⟨mul_mem hs.mem ht.mem, hs.isUnit.mul ht.isUnit,
   by rw [map_mul, hs.comap_eq, ht.comap_eq, one_mul]⟩

theorem trans (hs : (M-L).Rigid o s) (ht : (N-M).Rigid o t) :
    (N-L).Rigid o (t*s) := by
  simpa only [sub_add_sub_cancel] using ht.mul hs

theorem inv_of_mul (hs : L.Rigid o s) (e : s*t = 1) : (-L).Rigid o t := by
  refine ⟨inv_mem_of_mul hs.mem e, IsUnit.of_mul_eq_one_right s e, ?_⟩
  simpa only [map_mul, hs.comap_eq, map_one, one_mul] using congrArg o.comap e

theorem inv {u : X.Fnˣ} (h : L.Rigid o u) : (-L).Rigid o ↑(u⁻¹) :=
  h.inv_of_mul (Units.mul_inv _)

theorem pow (h : L.Rigid o s) (n : ℕ) : (n • L).Rigid o (s ^ n) :=
  ⟨pow_mem h.mem n, h.isUnit.pow n, by rw [map_pow, h.comap_eq, one_pow]⟩

theorem comap (h : L.Rigid o s) (f : Y ⟶ X) (hf : y ≫ f = o) :
    (L.pull f).Rigid y (f.comap s) :=
  ⟨L.comap_mem f h.mem, h.isUnit.map _, by rw [← comp_comap, hf, h.comap_eq]⟩

theorem extend (h : L.Rigid o s) (φ : A →+* B) :
    (L.base φ).Rigid (o.base φ) (X.extend φ s) :=
  ⟨L.extend_mem φ h.mem, h.isUnit.map _,
   (extend_comap φ o s).symm.trans (by rw [h.comap_eq, map_one])⟩

variable [X.ProperConnected]

/-- Uniqueness even among sections merely taking value 1 there. -/
theorem unique_of_mem (hs : L.Rigid o s) (ht : t ∈ L.sects) (e : o.comap t = 1) :
    s = t := by
  let u := hs.isUnit.unit
  have hu : L.Rigid o u := hs
  let v : X.Fn := ↑(u⁻¹)
  have hv : (-L).Rigid o v := hu.inv
  have hreg : v * t ∈ X.Reg := by
    simpa only [neg_add_cancel, mem_zero] using Line.mul_mem hv.mem ht
  apply hv.isUnit.mul_left_cancel
  change v * s = v * t
  rw [show v * s = 1 from Units.inv_mul u]
  have hc := reg_comap_const hreg (X.toPt ≫ o) (𝟙 X)
  rwa [id_comap, comp_comap, map_mul, hv.comap_eq, e, one_mul, map_one] at hc

theorem unique (hs : L.Rigid o s) (ht : L.Rigid o t) : s = t :=
  hs.unique_of_mem ht.mem ht.comap_eq

end Rigid

private theorem exists_rigid (h : L.Ready o) : ∃ s, L.Rigid o s := by
  obtain ⟨s,hs,u⟩ := pic_eq_zero.mp h.pic_eq
  let v : X.Fn := ↑(u.unit⁻¹)
  have hv : v ∈ (-L).sects := inv_mem (u := u.unit) hs
  have hou := (-L).comap_mem o hv
  rw [pull_neg, h.pull_eq, neg_zero, mem_zero] at hou
  have ht : X.toPt.comap (o.comap v) ∈ (0 : Line X).sects :=
    mem_zero.mpr (X.toPt.comap_reg hou)
  refine ⟨s * X.toPt.comap (o.comap v), ?_, u.mul ((Units.isUnit (u.unit⁻¹)).map _ |>.map _), ?_⟩
  · simpa only [add_zero] using mul_mem hs ht
  · rw [map_mul, ← comp_comap, show o ≫ X.toPt = 𝟙 (pt A) from rfl, id_comap,
        ← map_mul, show s*v=1 from Units.mul_inv u.unit, map_one]

open scoped Classical in
/-- Canonical trivialization. One if not applicable.
It has the intended canonical status on proper-connected spaces. -/
@[no_expose]
def canon (L : Line X) (o : pt A ⟶ X) : X.Fn :=
  if L = 0 then 1 else if h : L.Ready o then (exists_rigid h).choose else 1

@[simp] theorem canon_zero : (0 : Line X).canon o = 1 := by rw [canon, ite_eq_left rfl]

theorem canon_of_not_ready (h : ¬L.Ready o) : L.canon o = 1 := by simp [canon,h]

theorem Ready.rigid (h : L.Ready o) : L.Rigid o (L.canon o) := by
  by_cases e : L = 0
  · rw [e,canon_zero]; exact Rigid.one
  rw [canon, ite_eq_right e, dite_eq_left h]
  exact (exists_rigid h).choose_spec

@[simp] theorem canon_isUnit (L : Line X) (o : pt A ⟶ X) : IsUnit (L.canon o) := by
  by_cases h : L.Ready o
  · exact h.rigid.isUnit
  simp [canon_of_not_ready h]

@[simp] theorem canon_comap_basepoint (L : Line X) (o : pt A ⟶ X) :
    o.comap (L.canon o) = 1 := by
  by_cases h : L.Ready o
  · exact h.rigid.comap_eq
  simp [canon_of_not_ready h]

@[simp] theorem canon_basepoint (L : Line X) (o : pt A ⟶ X) {R} (x : pt A R) :
    L.canon o (o x) = 1 :=
  congrArg (Fn.eval x) (L.canon_comap_basepoint o)

def canonUnit (L : Line X) (o : pt A ⟶ X) : X.Fnˣ := (L.canon_isUnit o).unit

@[simp] theorem canonUnit_val (L : Line X) (o : pt A ⟶ X) :
    (L.canonUnit o).val = L.canon o := rfl

theorem Ready.canon_mem (h : L.Ready o) : L.canon o ∈ L.sects := h.rigid.mem

theorem Rigid.eq_canon [X.ProperConnected] (h : L.Rigid o s) : s = L.canon o :=
  h.unique h.ready.rigid

namespace Ready

theorem zero : (0 : Line X).Ready o := Rigid.one.ready

theorem rigid_unit (h : L.Ready o) : L.Rigid o (L.canonUnit o) := h.rigid

theorem add (h : L.Ready o) (k : M.Ready o) : (L+M).Ready o :=
  (h.rigid.mul k.rigid).ready

theorem neg (h : L.Ready o) : (-L).Ready o := h.rigid_unit.inv.ready

theorem nsmul (h : L.Ready o) (n : ℕ) : (n • L).Ready o := (h.rigid.pow n).ready

theorem symm (h : (M-L).Ready o) : (L-M).Ready o := neg_sub M L ▸ h.neg

theorem trans (h : (M-L).Ready o) (k : (N-M).Ready o) : (N-L).Ready o :=
  (h.rigid.trans k.rigid).ready

theorem pull (h : L.Ready o) (f : Y ⟶ X) (hf : y ≫ f = o) :
    (L.pull f).Ready y := (h.rigid.comap f hf).ready

theorem base (h : L.Ready o) (φ : A →+* B) :
    (L.base φ).Ready (o.base φ) := (h.rigid.extend φ).ready

theorem canon_mul_mem_iff (h : (M-L).Ready o) :
    (M-L).canon o * s ∈ M.sects ↔ s ∈ L.sects :=
  mul_mem_iff h.canon_mem (canon_isUnit _ _)

theorem comap_canon [Y.ProperConnected] (h : L.Ready o) (f : Y ⟶ X) (hf : y ≫ f = o) :
    f.comap (L.canon o) = (L.pull f).canon y :=
  (h.rigid.comap f hf).eq_canon

variable [X.ProperConnected]

theorem canon_add (h : L.Ready o) (k : M.Ready o) :
    (L+M).canon o = L.canon o * M.canon o :=
  (h.rigid.mul k.rigid).eq_canon.symm

theorem canon_trans (h : (M-L).Ready o) (k : (N-M).Ready o) :
    (N-L).canon o = (N-M).canon o * (M-L).canon o :=
  (h.rigid.trans k.rigid).eq_canon.symm

end Ready

@[simp] theorem ready_neg : (-L).Ready o ↔ L.Ready o :=
  ⟨fun h => neg_neg L ▸ h.neg, Ready.neg⟩

section
variable [X.ProperConnected] (L M) (o)

theorem canon_neg_mul : (-L).canon o * L.canon o = 1 := by
  by_cases h : L.Ready o
  · rw [← h.neg.canon_add h, neg_add_cancel, canon_zero]
  rw [canon_of_not_ready h, canon_of_not_ready (ready_neg.not.mpr h), mul_one]

theorem canon_mul_symm : (M-L).canon o * (L-M).canon o = 1 := by
  rw [← neg_sub L M, canon_neg_mul]

end

/-! ## Canonical pull of sections -/

/-- Pull-correct: pull along f and compensate by canonical factor to
target the indicated line. See `Ready.cpull_mem`. -/
def cpull (L : Line X) (f : Y ⟶ X) (P : Line Y) (y : pt A ⟶ Y) : X.Fn →ₗ[A] Y.Fn where
  toFun s := (P - L.pull f).canon y * f.comap s
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm]; rfl

variable {z : pt A ⟶ Z}

section
variable (L f P y s)

theorem cpull_def : L.cpull f P y s = (P - L.pull f).canon y * f.comap s := rfl

theorem cpull_apply {R} (u : Y R) :
    L.cpull f P y s u = (P - L.pull f).canon y u * s (f u) := rfl

@[simp] theorem cpull_pull : L.cpull f (L.pull f) y s = f.comap s := by
  rw [cpull_def, sub_self, canon_zero, one_mul]

end

namespace Ready

theorem cpull_mem_iff (h : (P - L.pull f).Ready y) :
    L.cpull f P y s ∈ P.sects ↔ f.comap s ∈ (L.pull f).sects :=
  h.canon_mul_mem_iff

theorem cpull_mem (h : (P - L.pull f).Ready y) (hs : s ∈ L.sects) :
    L.cpull f P y s ∈ P.sects := h.cpull_mem_iff.mpr (L.comap_mem f hs)

variable {g : Z ⟶ Y} {U : Line Z}

theorem cpull_cpull [Z.ProperConnected]
    (h : (P - L.pull f).Ready y) (k : (U - P.pull g).Ready z)
    (hg : z ≫ g = y) (s : X.Fn) :
    P.cpull g U z (L.cpull f P y s) = L.cpull (g ≫ f) U z s := by
  have e := h.pull g hg
  rw [pull_sub] at e
  rw [cpull_def, cpull_def, cpull_def, map_mul, h.comap_canon g hg,
      pull_sub, pull_comp, e.canon_trans k, comp_comap, mul_assoc]

variable [Y.ProperConnected]

theorem cpull_mul (h : (P - L.pull f).Ready y) (k : (Q - M.pull f).Ready y) (s t : X.Fn) :
    (L + M).cpull f (P + Q) y (s*t) = L.cpull f P y s * M.cpull f Q y t := by
  rw [cpull_def, cpull_def, cpull_def, map_mul, pull_add, add_sub_add_comm,
      h.canon_add k, mul_mul_mul_comm]

end Ready
end Line
end OAI.NumberTheory.BSD.RADCOM.AG
