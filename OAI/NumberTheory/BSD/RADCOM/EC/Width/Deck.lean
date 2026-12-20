/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.DeckTheta
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lower

/-!
# Deck laws for widths

At width n² times a standard width, an action of n-torsion,
independent of n. Functoriality with width pullbacks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {ι κ : Type} (c : ι → Color)

@[simp] theorem deck_zero (W : HMat ι) (s : (E.powX A c).Fn) : E.deck I c W 0 s = s :=
  Line.shift_zero ..

variable [CubeLaw] {c} {d : κ → Color} {W V : HMat ι} {g : Prop}
  {n : ℕ} {t u : pt A ⟶ E.powX A c}

theorem ready_lower (hn : 0 < n) (h : (W.lower n).Standard g c) :
    (E.width I c W - (E.width I c (W.lower n)).pull (n • 𝟙 _)).Ready 0 :=
  by simpa only [W.sq_lower hn] using E.ready_width_nsmul I h n

theorem deck_eq (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0) :
    E.deck I c W t =
      (E.width I c W).shift ((E.width I c (W.lower n)).pull (n • 𝟙 _)) t := by
  obtain ⟨k,rfl⟩ := addOrderOf_dvd_of_nsmul_eq_zero ht
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have ho : 0 < addOrderOf t := Nat.pos_of_mul_pos_right hn
  rw [HMat.lower_mul] at h ⊢
  exact (E.ready_lower I ho (h.raise hk)).shift_levels
    (E.ready_lower I hk h) (addOrderOf_nsmul_eq_zero _)

theorem deck_mem (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0)
    {s} (hs : s ∈ (E.width I c W).sects) :
    E.deck I c W t s ∈ (E.width I c W).sects := by
  rw [E.deck_eq I hn h ht]
  exact (E.ready_lower I hn h).shift_mem (Line.pull_nsmul_translate _ ht) hs

theorem deck_add (hn : 0 < n) (h : (W.lower n).Standard g c)
    (ht : n • t = 0) (hu : n • u = 0) (s : (E.powX A c).Fn) :
    E.deck I c W (t+u) s = E.deck I c W t (E.deck I c W u s) := by
  have ha : n • (t+u) = 0 := by rw [smul_add, ht, hu, add_zero]
  rw [E.deck_eq I hn h ha, E.deck_eq I hn h ht, E.deck_eq I hn h hu, Line.shift_add]

theorem deck_mul (hn : 0 < n) (h : (W.lower n).Standard g c)
    (k : (V.lower n).Standard g c) (ht : n • t = 0) (s s' : (E.powX A c).Fn) :
    E.deck I c (W+V) t (s*s') = E.deck I c W t s * E.deck I c V t s' := by
  have ha : ((W+V).lower n).Standard g c := by rw [HMat.lower_add]; exact h.add k
  rw [E.deck_eq I hn ha ht, E.deck_eq I hn h ht, E.deck_eq I hn k ht,
      HMat.lower_add, E.width_add I (k.raise hn), E.width_add I k, Line.pull_add]
  exact (E.ready_lower I hn h).shift_mul (E.ready_lower I hn k) ..

/-- Deck intertwines linear substitutions, at doubled lower width. -/
theorem widthPull_deck (hn : 0 < n) (h : (W.lower n).Doubled I.isSome c)
    {B : QMat ι κ} (hb : B.Integral I.isSome c d)
    {t : pt A ⟶ E.powX A d} (ht : n • t = 0) (s : (E.powX A c).Fn) :
    E.widthPull I c d W B (E.deck I c W (t ≫ E.lin I c d B) s) =
      E.deck I d (W.pull B) t (E.widthPull I c d W B s) := by
  have ht' : n • (t ≫ E.lin I c d B) = 0 := by
    rw [← (E.lin_additive ..).nsmul_comp, ht, (E.lin_additive ..).zero_comp]
  have hk : ((W.pull B).lower n).Standard I.isSome d := by
    rw [HMat.lower_pull]
    exact (h.pull hb).standard
  rw [E.deck_eq I hn h.standard ht', E.deck_eq I hn hk ht]
  exact (E.ready_lower I hn hk).cpull_shift_nsmul
    (E.ready_lower I hn h.standard) (E.lin_additive ..)
    (by rw [HMat.lower_pull]; exact E.ready_lin I h hb) ht s

theorem deck_widthPullN (hn : 0 < n) (h : W.Standard g c)
    (ht : n • t = 0) (s : (E.powX A c).Fn) :
    E.deck I c (n^2 • W) t (E.widthPullN I c W n s) =
      E.widthPullN I c W n s := by
  have hk : ((n^2 • W).lower n).Standard g c := by rw [W.lower_sq hn]; exact h
  rw [E.deck_eq I hn hk ht, W.lower_sq hn]
  exact Line.shift_cpull_nsmul ht s

/-- Intertwining width deck and ordinary unary theta deck
under row substitution, for degree divisible by twice n². -/
theorem row_thetaDeck (hn : 0 < n) (ht : n • t = 0)
    {a : Color} {v : QRow ι} (hv : v.Integral I.isSome (fun _ => a) c)
    {k : ℕ} (hk : 2 * n^2 ∣ k) (s : ((a.curve E).X A).Fn) :
    (k • (a.curve E).theta A).cpull (E.row I a c v) (E.width I c (k • v.sq)) 0
      ((a.curve E).thetaDeck k (t ≫ E.row I a c v) s) =
    E.deck I c (k • v.sq) t
      ((k • (a.curve E).theta A).cpull (E.row I a c v) (E.width I c (k • v.sq)) 0 s) := by
  rw [mul_comm] at hk
  obtain ⟨m, hk⟩ := hk
  rw [mul_assoc] at hk
  let j := 2*m
  change k = n^2 * j at hk
  have e : (k • v.sq).lower n = j • v.sq := by
    rw [hk, mul_smul, HMat.lower_sq _ hn]
  have hw : ((k • v.sq).lower n).Standard I.isSome c := by
    rw [e, show j = m * 2 by exact mul_comm .., mul_smul]
    exact hv.sq.doubled.standard.nsmul _
  subst k
  have hf := E.row_additive I a c v
  have ht' : n • (t ≫ E.row I a c v) = 0 := by rw [← hf.nsmul_comp, ht, hf.zero_comp]
  rw [(a.curve E).thetaDeck_eq hn ht', E.deck_eq I hn hw ht]
  exact (E.ready_lower I hn hw).cpull_shift_nsmul
    ((a.curve E).ready_theta_deg _ _) hf
    (by rw [e]; exact E.ready_row I hv (even_two_mul _)) ht s

end OAI.NumberTheory.BSD.RADCOM.Curve
