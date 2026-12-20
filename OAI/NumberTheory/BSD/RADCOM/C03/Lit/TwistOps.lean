/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineSat
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps

/-! # Lattice laws for twists -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Twist
open Sheet

variable {W : Coh} {g : Ground} (T : W.Twist g)
variable {d e : Bill} {A B : W.C.Ob}

lemma line_nonpos (hd : d.Over g) (h : d ≤ 0) :
    W.Below (T.line d) 1 := by
  simpa using T.monotone hd Bill.over_zero h

variable [W.Strict]

lemma comm (hd : d.Over g) (he : e.Over g) : W.Comm (T.line d) (T.line e) :=
  (T.monotone hd (hd.sup he) le_sup_left).comm_left
    (T.monotone he (hd.sup he) le_sup_right)

lemma join_one (hd : d.Over g) (he : e.Over g) (h : d ⊔ e = 0) :
    W.join (T.line d) (T.line e) = 1 := by
  have a := T.line_nonpos hd (h ▸ le_sup_left)
  have b := T.line_nonpos he (h ▸ le_sup_right)
  rw [← (a.join b).sub_im, a.im_join b, T.cover hd he h, Ob.sub_full]

lemma line_sup (hd : d.Over g) (he : e.Over g) :
    T.line (d ⊔ e) = W.join (T.line d) (T.line e) := by
  have hm := hd.sup he
  have h0 : (d - (d ⊔ e)) ⊔ (e - (d ⊔ e)) = 0 := by rw [← sup_sub, sub_self]
  have k := (T.comm (hd.sub hm) (he.sub hm)).join_mul (T.isLine hm).bundle
  rw [← T.line_add (hd.sub hm) hm, ← T.line_add (he.sub hm) hm,
    T.join_one (hd.sub hm) (he.sub hm) h0] at k
  simpa using k.symm

end OAI.NumberTheory.BSD.RADCOM.Coh.Twist

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Twist
open Sheet

variable {W : Coh} (T : W.Twist ⊤)

lemma all_add (d e : Bill) : T.line (d+e) = T.line d * T.line e :=
  T.line_add (by simp) (by simp)

lemma all_mono {d e : Bill} (le : d ≤ e) : W.Below (T.line d) (T.line e) :=
  T.monotone (by simp) (by simp) le

lemma all_deg (d : Bill) : W.d (T.line d) = d.deg := T.d_line (by simp)

variable [W.Strict]

lemma all_sup (d e : Bill) : T.line (d ⊔ e) = W.join (T.line d) (T.line e) :=
  T.line_sup (by simp) (by simp)

end OAI.NumberTheory.BSD.RADCOM.Coh.Twist
