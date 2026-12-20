/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Patch
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Patch operations -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Budget Mold Mold.Mat

variable (W : Coh) [W.Coords] {r : RP} {S : Zone r} {h k c d : ℝ}
variable {X Y Z T : Mold} {A A' : X.Mat Y}

lemma patch_add (p : 0 ≤ h) (ha : A.Local S c) (ha' : A'.Local S c) :
    W.patch S h c (A+A') = W.patch S h c A + W.patch S h c A' := by
  obtain ⟨_,m⟩ := ha.masked p
  obtain ⟨_,n⟩ := ha'.masked p
  apply W.patch_eq (m.add n)
  rw [W.lit.map_add m.gl n.gl]
  exact (W.specializes_patch p m).add (W.specializes_patch p n) (W.extended r)

lemma patch_zero (S : Zone r) (p : 0 ≤ h) (c : ℝ)
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (e : X.grade = Y.grade) :
    W.patch S h c (0 : X.Mat Y) =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) := by
  have z : (0 : X.Mat Y).Local S c := local_zero hx hy e
  have i := W.patch_add p z z
  rw [add_zero] at i
  chase only [i,W.patch_on S h c (0 : X.Mat Y)]

lemma patch_eq_zero (p : 0 ≤ h) (ha : A.Local S (c-h)) :
    W.patch S h c A =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) := by
  rw [← W.patch_zero S p c ha.src ha.tgt ha.grade]
  exact W.patch_congr p (ha.mono (sub_le_self _ p)) (by simpa using ha.low)

lemma patch_comp {B : Z.Mat X} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S d) :
    W.patch S h (c+d) (A ⊚ₘ B) =
      (W.place r).shiftArr d (W.patch S h c A) ⊚ W.patch S h d B := by
  obtain ⟨_,m⟩ := ha.masked p
  obtain ⟨_,n⟩ := hb.masked p
  apply W.patch_eq (m.comp n p)
  rw [W.lit.map_comp m.gl n.gl, add_comm c d, Place.shift_add]
  exact ((W.specializes_patch p m).shift (W.extended r) (W.place r) d).comp
    (W.specializes_patch p n) (W.extended r)

lemma patch_comp_zero {B : Z.Mat X} (p : 0 ≤ h) (ha : A.Local S c) (hb : B.Local S 0) :
    W.patch S h c (A ⊚ₘ B) = W.patch S h c A ⊚ W.patch S h 0 B := by
  simpa using W.patch_comp p ha hb

lemma patch_specializes (S : Zone r) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) c) {g : W.C.Arr}
    (s : (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map A) g) :
    W.patch S h c A =
      W.project S ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚ g :=
  W.patch_of_model (Models.self ha hl) s

lemma patch_specializes_zero (S : Zone r) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) 0) {g : W.C.Arr}
    (s : (W.place r).Specializes h (W.lit.obj X) (W.lit.obj Y) (W.lit.map A) g) :
    W.patch S h 0 A = W.project S ((W.place r).red h (W.lit.obj Y)) ⊚ g := by
  simpa using W.patch_specializes S ha hl (g := g) (by simpa)

lemma patch_id (S : Zone r) (p : 0 ≤ h) (hx : X.Good ⊤) :
    W.patch S h 0 X.id = W.project S ((W.place r).red h (W.lit.obj X)) := by
  have s := (W.place r).specializes_id p (W.lit.bundle hx)
  rw [← W.lit.map_id hx] at s
  rwₒ [W.patch_specializes_zero S (global_id hx) (local_id hx) s, Arr.comp_id]

lemma patch_step (p : 0 ≤ h) (ha : A.Local S c) (le : c ≤ d) :
    W.patch S h d A =
      (W.place r).step c d ((W.place r).red h (W.lit.obj Y)) ⊚ W.patch S h c A := by
  obtain ⟨_,m⟩ := ha.masked p
  apply W.patch_eq (m.mono le)
  have s := (W.place r).specializes_step (W.place r) p (W.lit.bundle ha.tgt) le
  have i := s.comp (W.specializes_patch p m) (W.extended r)
  rwa [Place.redArr_step,Arr.id_comp] at i
  exact W.lit.map_tgt _

lemma patch_shift_on (S : Zone r) (h c : ℝ) (A : X.Mat Y) :
    W.patch S h c A :ₒ (W.place r).red h (W.lit.obj X) ⟶
      (W.place r).shift c ((W.place r).red h (W.lit.obj Y)) := by
  rw [← Place.red_shift]
  exact W.patch_on ..

namespace Map
variable {W} {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
