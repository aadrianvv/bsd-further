/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Chart
public import OAI.NumberTheory.RankCircuits.Assembly.Realize

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Square Window

namespace Mesh

variable (P : Mesh)

/-- Mesh arcs shifted by a log offset. -/
@[internal] def arc (i : P.I) (x : ℝˢ) := fence (P.left i + x) P.ℓ

@[internal] def rail (i : P.I) (n : ℤ) := P.arc i ((n:ℝˢ)*std P.d)

lemma arc_ell (i x) : (P.arc i x).ell = P.ℓ := fence.ell P.short.1

lemma arc_subset (i x) : P.arc i x ⊆ fence x (std P.d) :=
  fence.subset P.short.1 (by trop [P.placement i]) (by trop [P.placement i])

end Mesh

lemma pp_scale (p : Nat.Primes) (k : ℕ) :
    hexp (std (k * logp p)) = (p.val:ℝˢ) ^ k := by
  standardize
  rw [logp,exp_nat_mul,exp_log (by exact_mod_cast p.property.pos)]

namespace Chart
variable {D : Dial} (C : Chart D)

@[internal] def low (a : D.Arc) := fence (C.lo a) C.mesh.ℓ

@[internal] def high (a : D.Arc) := fence (C.hi a) C.mesh.ℓ

lemma high_ell (a) : (C.high a).ell = C.mesh.ℓ := fence.ell C.mesh.short.1

lemma scale (a) :
    (C.low a).scale ((C.p.1.val:ℝˢ)^ppow C.p) = C.high a := by
  rw [low,← pp_scale, fence.scale C.mesh.short.1]
  rfl

lemma low_subset (ε a) (h : C.Hit a) : C.low a ⊆ (C.q.slot ε).I := by
  rw [Strip.slot_I]
  have v := (C.contain a h).1
  rw [std_add] at v
  exact fence.subset C.mesh.short.1 v.1 v.2

lemma high_subset (ε a) (h : C.Hit a) : C.high a ⊆ (C.r.slot ε).I := by
  rw [Strip.slot_I]
  have v := (C.contain a h).2
  rw [std_add] at v
  exact fence.subset C.mesh.short.1 v.1 v.2

lemma rail (a n) (hr : C.rise a = std n) :
    C.low a = C.mesh.rail a n ∧
      C.high a = C.mesh.rail a (n + ppow C.p) := by
  unfold low high Mesh.rail Mesh.arc hi lo
  rw [hr]
  standardize
  constructor
  · rfl
  · simp only [Int.cast_add,Int.cast_natCast,add_mul, shift,add_assoc]

end Chart

namespace Layout
variable {I E : Type} (L : Layout I E) {S} (h : L.Legal S)
include h

variable (D : Dial) (e e' : E)
    (hp : (L.step e).q.1 = (L.step e').q.1)
    (a a')
    (ha : (L.chart D e).Hit a)
    (ha' : (L.chart D e').Hit a')
    (ne : (e,a) ≠ (e',a'))

include hp ha ha' ne in
lemma low_apart : ((L.chart D e).low a).Apart ((L.chart D e').low a') := by
  apply fence.apart (Mesh.short _).1 (Mesh.short _).1
  intro t ht ht'
  have w := L.low_unique h _ _ hp _ _ ha ha' _ ht ht'
  exact ne (Prod.ext w.1 w.2)

end Layout

namespace Strip
variable (q : Strip) (D : Dial)

abbrev mesh := D.mesh q.ℓ q.pos

@[internal] def arc (a : D.Arc) := (q.mesh D).arc a (std q.x)

lemma arc_ell (a) : (q.arc D a).ell = (q.mesh D).ℓ := Mesh.arc_ell ..

lemma arc_subset (a ε) : q.arc D a ⊆ (q.slot ε).I := by
  rw [Strip.slot_I]
  exact (q.mesh D).arc_subset ..

end Strip

namespace Return.Pair
variable {q q' : Strip} {e : Return} (h : e.Pair q q') (D : Dial)
include h

end Return.Pair

namespace Layout.Legal
variable {I E : Type} {L : Layout I E} {S} (h : L.Legal S)
include h

lemma line [Fintype I] : ∃ x : ℝ, ∀ i : I,
    x ≤ (L.slot (i,false)).x ∧
      (L.slot (i,false)).x + (L.slot (i,false)).ℓ < x + logp L.ret.p := by
  cases isEmpty_or_nonempty I
  · exact ⟨0,fun i => isEmptyElim i⟩
  obtain ⟨j,-,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => (L.slot (i,false)).x) Finset.univ_nonempty
  exact ⟨_,fun i => ⟨hj _ (Finset.mem_univ i), h.span i j⟩⟩
