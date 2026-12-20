/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Signature
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Force

/-!
# Realizations in Coh

Consequences of the definition: integral = actual arrows, tight =
actual arrows with saturated image, isometries = actual isos.
Strict identification of interval operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

namespace Coh

/-! ## Tightness test in a coherent category -/

variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}

theorem saturated_im_iff (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    W.Saturated B f.im ↔
    W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im = W.d A := by
  have e := W.η.cut_imT f
  rw [(b.saturated_ker hf).deg_eq (W.η.cut_kerT f)]
  have add : W.charge f.ker + W.charge f.im = W.d A := by
    rw [add_comm, ← hf.src]
    exact W.charge.arr_add_ker f
  rw [← add, add_right_inj]
  refine ⟨fun h => h.deg_eq e, fun h => ?_⟩
  have q : W.Reg B (W.η.arr f).im := ⟨⟨b, by wt⟩, f.im, by wt, e⟩
  rw [← W.sat_eq_of_le (by wt) e h.le]; exact q.saturated

theorem epi_of_saturated_im (t : f.tgt = B) (s : W.Saturated B f.im)
    (e : (W.η.arr f).Epi) : f.Epi := by
  rw [Epi, ← s.sat_eq (W.η.cut_imT f), e.im,
    show (W.η.arr f).tgt = W.η.ob B by wt, W.sat_full, t]

variable {W} {g : W.G.Arr}

theorem Integral.saturated_iff (h : W.Integral A B g) :
    W.Saturated B (W.lift A B g).im ↔
    W.deg A g.ker + W.deg B g.im = W.d A := by
  rw [W.saturated_im_iff (W.lift_on ..) h.right, h.eta_lift]

theorem Integral.epi_lift (h : W.Integral A B g)
    (s : W.Saturated B (W.lift A B g).im) (e : g.Epi) :
    (W.lift A B g).Epi :=
  W.epi_of_saturated_im (by wt) s (by rwa [h.eta_lift])

end Coh

namespace Envelope.Realization

variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)
  {A B : S.F} {f : W.G.Arr} {X : W.G.Cut}

theorem d (a : S.Ok A) : W.d (r.send A) = c.d A := by
  rw [← W.deg_full, Chart.d, ← r.eta a]
  exact r.deg ((r.reg a).mp (r.bundle a).reg_full)

theorem metric (h : r.Onto) (cm : W.G.Complete) (hc : c.Closed) :
    W.Metric where
  complete := cm
  closed := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    have e : {p : W.G.Cut × ℝ | W.Reg (r.send A) p.1 ∧ p.2 ≤ W.deg (r.send A) p.1} =
        {p | c.Reg A p.1 ∧ p.2 ≤ c.deg A p.1} := by
      ext p
      rw [Set.mem_ofPred, Set.mem_ofPred, r.reg a]
      exact and_congr_right fun q => by rw [r.deg q]
    rw [e]; exact (hc a).closed
  bdd := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    obtain ⟨d,hd⟩ := (hc a).bdd
    refine ⟨d, fun X g => ?_⟩
    have q := (r.reg a).mp g
    rw [r.deg q]; exact hd q

theorem rational (h : c.Rational A B f) : W.Rational (r.send A) (r.send B) f :=
  ⟨r.bundle h.ok_src, r.bundle h.ok_tgt,
    by rw [r.eta h.ok_src, r.eta h.ok_tgt]; exact h.on,
    by rw [← r.plus h.ok_src h.ok_tgt, r.reg (S.ok_plus h.ok_src h.ok_tgt)]; exact h.reg⟩

theorem rational_iff (a : S.Ok A) (b : S.Ok B) :
    W.Rational (r.send A) (r.send B) f ↔ c.Rational A B f := by
  refine ⟨fun h => ⟨a, b, ?_, ?_⟩, r.rational⟩
  · rw [← r.eta a, ← r.eta b]; exact h.on
  · rw [← r.reg (S.ok_plus a b), r.plus a b]; exact h.graph

theorem pole (h : c.Rational A B f) :
    W.pole (r.send A) (r.send B) f = c.pole A B f := by
  rw [Coh.pole, Chart.pole, r.d h.ok_src, ← r.plus h.ok_src h.ok_tgt, r.deg h.reg]

variable [W.Strict]

theorem integral (h : c.Integral A B f) : W.Integral (r.send A) (r.send B) f :=
  (r.rational h.toRational).pole_zero_iff.mp ((r.pole h.toRational).trans h.pole_eq)

theorem integral_iff (a : S.Ok A) (b : S.Ok B) :
    W.Integral (r.send A) (r.send B) f ↔ c.Integral A B f := by
  refine ⟨fun h => ?_, r.integral⟩
  have q := (r.rational_iff a b).mp h.rational
  exact ⟨q, (r.pole q).symm.trans h.pole_zero⟩

theorem saturated_iff (h : c.Integral A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im ↔
    c.deg A f.ker + c.deg B f.im = c.d A := by
  have g := r.integral h
  rw [g.saturated_iff, r.deg ((r.reg h.ok_src).mp g.rational.reg_ker),
    r.deg ((r.reg h.ok_tgt).mp g.rational.reg_im), r.d h.ok_src]

theorem saturated (h : c.Tight A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im :=
  (r.saturated_iff h.toIntegral).mpr h.deg_ker_im

theorem epi_lift (h : c.Tight A B f) (e : f.Epi) :
    (W.lift (r.send A) (r.send B) f).Epi :=
  (r.integral h.toIntegral).epi_lift (r.saturated h) e

theorem tight_iff (a : S.Ok A) (b : S.Ok B) :
    c.Tight A B f ↔ W.Integral (r.send A) (r.send B) f ∧
      W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im := by
  refine ⟨fun h => ⟨r.integral h.toIntegral, r.saturated h⟩, fun g => ?_⟩
  have h := (r.integral_iff a b).mp g.1
  exact ⟨h, (r.saturated_iff h).mp g.2⟩

theorem isom (h : c.Isom A B f) : W.Isom (r.send A) (r.send B) f :=
  have g := r.integral h.toIntegral
  ⟨g, g.mono_lift.mpr h.iso.mono, r.epi_lift h.toTight h.iso.epi⟩

theorem isom_iff (a : S.Ok A) (b : S.Ok B) :
    W.Isom (r.send A) (r.send B) f ↔ c.Isom A B f := by
  refine ⟨fun h => ⟨(r.tight_iff a b).mpr ⟨h.toIntegral, ?_⟩, h.iso⟩, r.isom⟩
  rw [h.iso_lift.epi.im, W.tgt_lift]; exact W.saturated_full _

/-! ## Strict sub- and quotient identification -/

theorem sub_of_tight (h : c.Tight B A ((S.η A).incl X)) (x : c.Reg A X) :
    r.send B = W.pre (r.send A) X := by
  have u := (r.reg h.ok_tgt).mpr x
  rw [← r.eta h.ok_tgt] at h
  have g := r.integral h.toIntegral
  have m := g.mono_lift.mpr (mono_incl ..)
  have k := (r.saturated h).sat_eq (X := X)
    ((W.η.cut_imT _).trans <| by rw [g.eta_lift]; exact im_incl u.le)
  have e := W.force_incl (W.lift_on ..) m k.symm (by rw [u.eta_sat, g.eta_lift])
    (fun n => (n g.left).elim)
  simpa only [W.src_lift, src_incl, Coh.pre] using congrArg Arr.src e

variable {q : S.Shapes}

theorem move (hf : c.Full q) (a : S.Ok A) (s : f.src = S.η A) (i : f.Iso) :
    r.send (q.move A f) = W.transport (r.send A) f :=
  (r.isom (hf.move a s i)).transport_eq.symm

end Envelope.Realization
end OAI.NumberTheory.BSD.RADCOM
