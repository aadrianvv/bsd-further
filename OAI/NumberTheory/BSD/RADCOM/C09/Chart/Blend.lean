/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import Mathlib.Tactic.Ring

/-!
# Nonnegative finite linear combinations of charts

Here `c.Blend w cs` means that the `cs i` are lawful,
have the same regularity domain as `c`, and their degrees combine
to the degree of `c` there with nonnegative weights. Most lemmas
require the family nonempty.

Use `Blend.of_sum` for the case of unit weights.

Blends preserve not only lawfulness but also the graph-arrow classes;
if a weight is positive, integrality or tightness after blending implies
integrality or tightness at that index.

This does *not* address preservation of closedness (it can fail if
the weights vanish).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet} {S : Shell G} {ι : Type*} [Fintype ι]

structure Blend (c : Chart S ℝ) (w : ι → ℝ) (cs : ι → Chart S ℝ) : Prop where
  nonneg (i) : 0 ≤ w i
  lawful (i) : (cs i).Law
  reg (i) {A X} : c.Reg A X ↔ (cs i).Reg A X
  deg {A X} : c.Reg A X → c.deg A X = ∑ i, w i * (cs i).deg A X

namespace Blend

variable {c : Chart S ℝ} {w : ι → ℝ} {cs : ι → Chart S ℝ}

theorem of_sum (lawful : ∀ i, (cs i).Law)
    (reg : ∀ i {A X}, c.Reg A X ↔ (cs i).Reg A X)
    (deg : ∀ {A X}, c.Reg A X → c.deg A X = ∑ i, (cs i).deg A X) :
    c.Blend 1 cs where
  nonneg _ := zero_le_one
  lawful := lawful
  reg := reg
  deg h := by simp only [Pi.one_apply, one_mul]; exact deg h

variable (h : c.Blend w cs) {A B : S.F} {f : G.Arr}
include h

theorem rational_iff (i) :
    c.Rational A B f ↔ (cs i).Rational A B f :=
  ⟨fun r => ⟨r.ok_src, r.ok_tgt, r.on, (h.reg i).mp r.reg⟩,
   fun r => ⟨r.ok_src, r.ok_tgt, r.on, (h.reg i).mpr r.reg⟩⟩

variable [Nonempty ι]
local notation "i₀" => (Classical.arbitrary ι)

theorem d (a : S.Ok A) : c.d A = ∑ i, w i * (cs i).d A :=
  h.deg ((h.reg i₀).mpr ((h.lawful i₀).full a))

theorem pole (r : c.Rational A B f) :
    c.pole A B f = ∑ i, w i * (cs i).pole A B f := by
  unfold Chart.pole
  rw [h.d r.ok_src, h.deg r.reg]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem integral (hf : ∀ i, (cs i).Integral A B f) : c.Integral A B f := by
  have r := (h.rational_iff i₀).mpr (hf i₀).toRational
  refine ⟨r, ?_⟩
  simp [h.pole r, fun i => (hf i).pole_eq]

theorem corr {T : Shell G} {e : Chart T ℝ} {es : ι → Chart T ℝ}
    {B : T.F} (k : e.Blend w es)
    (hf : ∀ i, (cs i).Corr (es i) A B f) :
    c.Corr e A B f where
  ok_src := (hf i₀).ok_src
  ok_tgt := (hf i₀).ok_tgt
  on := (hf i₀).on
  iso := (hf i₀).iso
  iff hX := by rw [h.reg i₀, k.reg i₀]; exact (hf i₀).iff hX
  eq {X} hx := by
    have hy := (k.reg i₀).mpr ((hf i₀).map (h.lawful _) ((h.reg _).mp hx))
    rw [h.deg hx, k.deg hy]
    exact Finset.sum_congr rfl fun i _ => by rw [(hf i).eq ((h.reg _).mp hx)]

theorem «match» (hf : ∀ i, (cs i).Match A B f) : c.Match A B f :=
  h.corr h hf

theorem law_frame (a : S.Ok A) : (c.D A).Law := by
  have bot := (h.reg i₀).mpr ((h.lawful i₀).bot a)
  have inf {x y} (hx : c.Reg A x) (hy : c.Reg A y) : c.Reg A (x ⊓ y) :=
    (h.reg i₀).mpr ((h.lawful i₀).inf ((h.reg _).mp hx) ((h.reg _).mp hy))
  have sup {x y} (hx : c.Reg A x) (hy : c.Reg A y) : c.Reg A (x ⊔ y) :=
    (h.reg i₀).mpr ((h.lawful i₀).sup ((h.reg _).mp hx) ((h.reg _).mp hy))
  refine ⟨sup, inf, bot, ?_, ?_⟩
  · change c.deg A ⊥ = 0
    simp [h.deg bot, fun i => (h.lawful i).deg_bot a]
  · intro x y hx hy
    change c.deg A x + c.deg A y ≤ c.deg A (x ⊓ y) + c.deg A (x ⊔ y)
    rw [h.deg hx, h.deg hy, h.deg (inf hx hy), h.deg (sup hx hy),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((h.lawful i).supermod ((h.reg i).mp hx) ((h.reg i).mp hy)) (h.nonneg i)

theorem law : c.Law where
  ok hx := (h.lawful i₀).ok ((h.reg _).mp hx)
  le hx := (h.lawful i₀).le ((h.reg _).mp hx)
  full a := (h.reg i₀).mpr ((h.lawful i₀).full a)
  law := h.law_frame
  reg_box_iff a b hX hY := by
    rw [h.reg i₀, h.reg i₀, h.reg i₀]
    exact (h.lawful i₀).reg_box_iff a b hX hY
  deg_box hx hy := by
    have hb := (h.reg i₀).mpr ((h.lawful i₀).box ((h.reg _).mp hx) ((h.reg _).mp hy))
    rw [h.deg hb, h.deg hx, h.deg hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(h.lawful i).deg_box ((h.reg _).mp hx) ((h.reg _).mp hy), mul_add]
  match_swap a b := h.match fun i => (h.lawful i).match_swap a b
  match_assoc a b c := h.match fun i => (h.lawful i).match_assoc a b c
  match_swap23 a b c := h.match fun i => (h.lawful i).match_swap23 a b c
  integral_id a := h.integral fun i => (h.lawful i).integral_id a

theorem defect (r : c.Rational A B f) :
    c.deg A f.ker + c.deg B f.im - c.d A =
    ∑ i, w i * ((cs i).deg A f.ker + (cs i).deg B f.im - (cs i).d A) := by
  rw [h.deg (r.ker h.law), h.deg (r.im h.law), h.d r.ok_src]
  simp [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem tight (hf : ∀ i, (cs i).Tight A B f) : c.Tight A B f := by
  have r := h.integral fun i => (hf i).toIntegral
  refine ⟨r, sub_eq_zero.mp ?_⟩
  simp [h.defect r.toRational, fun i => (hf i).deg_ker_im]

theorem isom (hf : ∀ i, (cs i).Isom A B f) : c.Isom A B f :=
  ⟨h.tight (fun i => (hf i).toTight), (hf i₀).iso⟩

theorem full [G.Ab] {q} (hs : ∀ i, (cs i).Full q) : c.Full q where
  incl hx := h.tight fun i => (hs i).incl ((h.reg i).mp hx)
  proj hx := h.tight fun i => (hs i).proj ((h.reg i).mp hx)
  move a e hf := h.isom fun i => (hs i).move a e hf

variable [G.Length] [G.Tensor] [G.Rectangle]

end Blend
end OAI.NumberTheory.BSD.RADCOM.Chart
