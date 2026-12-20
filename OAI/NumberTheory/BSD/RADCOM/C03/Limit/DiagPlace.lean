/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagT
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

/-! Places on diagonal links. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.BundleLaws] [L.FractionLaws]
variable {Z : Coh} [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
variable {v : ∀ i, (W i).Place} {w : V.Place} {z : Z.Place}

namespace Diag
variable {F : ∀ i, Z.Strong (W i)} {D : L.Diag F}
variable {a : L.BLink} {A : Z.C.Ob}

theorem IsB.red (m : D.IsB a A) (p : L.Lines v w) (r : ∀ᶠ i in U, (F i).Places z (v i))
    {h : ℝ} (hh : 0 ≤ h) : D.IsT (p.red hh a) (z.red h A) where
  tor := z.tor_red hh A
  src := by
    filter_upwards [m.src,r] with i mi ri
    simp only [Lines.src_red, mi, ri.red]
  tgt := by rw [Lines.tgt_red, m.tgt, (D.places p r).red]
  pres := by
    refine ⟨A,_,z.reduce_on h A, m, ?_, ?_⟩
    · filter_upwards [m.src,r] with i mi ri
      simp only [Lines.p_red, mi, ri.reduce]
    · rw [Lines.q_red, m.tgt, (D.places p r).reduce]

variable (D)

theorem isT_red (p : L.Lines v w) (r : ∀ᶠ i in U, (F i).Places z (v i))
    {h : ℝ} (hh : 0 ≤ h) (ha : Z.Bundle A) : D.IsT (p.red hh (D.blink ha)) (z.red h A) :=
  (D.isB_blink ha).red p r hh

theorem specPlaces [L.CutLaws] (p : L.Specializes v w)
    (r : ∀ᶠ i in U, (F i).SpecPlaces z (v i)) :
    D.SpecPlaces z w := by
  have t := r.mono fun _ ri => ri.toPlaces
  have ext : z.Extended := by obtain ⟨i,ri⟩ := r.exists; exact ri.left
  refine ⟨D.places p.toLines t, ext, p.right, ?_⟩
  intro h A X hh hx
  exact ((D.isT_red p.toLines t hh hx.bundle).cut (ext.spec_le hh hx)).eq_of
    (p.spec hh (D.blink hx.bundle) (D.link_cut hx.le))
    (r.mono fun _ ri => ri.spec hh hx)

end Diag

namespace Const
variable {L : Ultra U (fun _ => Z) V} [L.BundleLaws] [L.FractionLaws]
    (D : L.Const) {A : Z.C.Ob}

theorem const_isT_red (p : L.Lines (fun _ => z) w)
    {h : ℝ} (hh : 0 ≤ h) (ha : Z.Bundle A) :
    D.IsT (p.red hh (D.blink ha)) (z.red h A) :=
  D.isT_red p (.of_forall fun _ => Coh.Map.places_id z) hh ha

end Const
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
