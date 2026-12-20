/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Clip
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

lemma agree_zone {x y} (hx : x ∈ b.zone s) (hy : y ∈ b.zone s)
    (h : ∀ i ∈ s, b.get i x = b.get i y) : x = y := by
  refine b.ext fun i => ?_
  by_cases hi : i ∈ s
  · exact h i hi
  rw [hx i hi,hy i hi]

def localZone (i) : b.zone {i} ≃ₜ* X i where
  toFun g := b.get i g
  invFun x := ⟨b.send i x,b.send_mem (s := {i}) rfl _⟩
  left_inv g := Subtype.ext (b.send_get g.property)
  right_inv := b.get_send i
  map_mul' _ _ := map_mul _ _ _
  continuous_toFun := (b.continuous_get i).comp continuous_subtype_val
  continuous_invFun := (b.continuous_send i).subtype_mk _

variable [ContinuousMul G]

def split (s : Set ι) : G ≃ₜ* (b.zone s × b.zone sᶜ) where
  toFun g := (⟨b.clip s g,b.clip_mem _ _⟩,⟨b.clip sᶜ g,b.clip_mem _ _⟩)
  invFun z := z.1 * (z.2 : G)
  left_inv g := b.clip_mul_compl s g
  right_inv z := by
    rcases z with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    simp [b.clip_of_mem hx, b.clip_of_mem hy,
      b.clip_of_disjoint disjoint_compl_right hy,
      b.clip_of_disjoint disjoint_compl_left hx]
  map_mul' x y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def splitWithin {H A B : Subgroup G} (d : Disjoint s t)
    (hz : H ≤ b.zone (s ∪ t)) (az : A ≤ b.zone s) (bz : B ≤ b.zone t)
    (a : A ≤ H) (c : B ≤ H)
    (ha : ∀ x ∈ H, b.clip s x ∈ A) (hc : ∀ x ∈ H, b.clip t x ∈ B) :
    H ≃ₜ* (A × B) where
  toFun g := (⟨_,ha _ g.property⟩,⟨_,hc _ g.property⟩)
  invFun z := ⟨_,mul_mem (a z.1.property) (c z.2.property)⟩
  left_inv g := Subtype.ext ((b.clip_union d g).symm.trans
    (b.clip_of_mem (hz g.property)))
  right_inv z := by
    rcases z with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    simp [b.clip_of_mem (az hx), b.clip_of_mem (bz hy),
      b.clip_of_disjoint d (bz hy), b.clip_of_disjoint d.symm (az hx)]
  map_mul' x y := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def splitZone (d : Disjoint s t) : b.zone (s ∪ t) ≃ₜ* (b.zone s × b.zone t) :=
  b.splitWithin d le_rfl le_rfl le_rfl
    (b.zone_mono Set.subset_union_left) (b.zone_mono Set.subset_union_right)
    (fun _ _ => b.clip_mem _ _) (fun _ _ => b.clip_mem _ _)

end OAI.NumberTheory.RankCircuits.LT.Bank
