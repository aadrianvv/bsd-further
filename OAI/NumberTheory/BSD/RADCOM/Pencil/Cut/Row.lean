/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic

/-!
# Column and row with explicit endpoints

Also actions, columns and rows as natural transformations into a width shift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} (F : Pen T C)
variable (u v : HMat ℕ) (s t : T.A)

/-- Signed row from u to v. -/
def rowMap : C.Arr :=
  (-F.map u v t).copair (F.map u v s)

@[simp, wt] lemma src_rowMap :
    (F.rowMap u v s t).src = F.obj u ⊞ F.obj u := by unfold rowMap; wt

@[simp, wt] lemma tgt_rowMap : (F.rowMap u v s t).tgt = F.obj v := by unfold rowMap; wt

lemma rowMap_on : F.rowMap u v s t :ₒ (F.obj u ⊞ F.obj u) ⟶ F.obj v := by wt


lemma row_eq_rowMap (d) : F.row u d s t = F.rowMap (u+d) (u+d+d) s t := rfl

lemma rowMap_eq_row : F.rowMap u v s t = F.row (u-(v-u)) (v-u) s t := by
  rw [row_eq_rowMap, sub_add_cancel, add_sub_cancel]

variable {F u v s t} {G : Pen T C} {a : HMat ℕ → C.Arr} {D : Set (HMat ℕ)}

lemma HomOn.rowMap (ha : F.HomOn G a D) (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    G.rowMap u v s t ⊚ (a u ⊞ a u) = a v ⊚ F.rowMap u v s t := by
  have := ha.on hu; have := ha.on hv
  rwₒ [Pen.rowMap, Pen.rowMap, Arr.copair_plus, Arr.comp_copair,
    Arr.neg_comp, Arr.comp_neg, ha.natural hu hv hs, ha.natural hu hv ht]

namespace Act

variable (hf : F.Act) {d : HMat ℕ}
include hf

lemma homOn_map (hD : D ⊆ F.dom ∩ (F.shift d).dom) (hs : s ∈ T.H d) :
    F.HomOn (F.shift d) (fun u => F.map u (u+d) s) D where
  on _ := F.map_on ..
  natural {u v _} hu hv hr :=
    hf.map_square (hD hu).1 (hD hu).2.2 (hD hv).1 (hD hv).2.2
      (by simpa using hs) hr (by abel)

lemma homOn_row (hD : D ⊆ F.dom ∩ (F.shift d).dom) (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    (F.plus F).HomOn (F.shift d) (fun u => F.rowMap u (u+d) s t) D := by
  have h := hf.homOn_map hD ht
  have h' : F.HomOn (F.shift d) (fun u => -F.map u (u+d) t) D := {
    on hu := (h.on hu).neg
    natural hu hv hr := by rw [Arr.comp_neg, Arr.neg_comp, h.natural hu hv hr] }
  exact h'.copair (hf.homOn_map hD hs)

end Act

end OAI.NumberTheory.BSD.RADCOM.Pen
