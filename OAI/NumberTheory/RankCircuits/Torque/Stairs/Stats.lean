/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Ramp
public import OAI.NumberTheory.RankCircuits.Flags.Pair

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Stairs

open NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {tail : ℝˢ → V.Sub} {P : V.Flag}

lemma Follows.lift (h : Follows tail P) (f : V.Sub → G.R) (b : f ⊥ = 0)
    (l : Legal f := by legal) :
    P.lift f = avg (fun i => f (tail (frac i)) - wish i * f ⊤) := by
  rw [h.on.lift _,b,mul_zero,sub_zero,res_lo]
  simp only [h.used]
  rw [avg_sub (fun i => f (P.cut ((grid G).right i))) (fun i => wish i * f ⊤),
    avg_mul wish _, avg_wish]
  unfold avg
  ring

lemma Fair.tr (h : Fair tail P) : P.tr = 0 := by
  rw [Flag.tr,h.toFollows.lift _ (by simp)]
  simp only [h.bell,Sub.dim_top,sub_self,avg_const]

/-- Centered suffix profile. -/
def profile (tail : ℝˢ → V.Sub) (X : V.Flag) (i) :=
  X.moment (tail (frac i)) - wish i * X.tr

lemma Follows.profile_legal (h : Follows tail P) (X : V.Flag) : Legal (profile tail X) := by
  change Legal (fun i => _)
  simp only [profile,h.used]; legal

lemma Follows.pair (h : Follows tail P) (X : V.Flag) :
    P.pair X = avg (profile tail X) := by
  rw [Flag.pair,h.lift _ (by simp)]
  simp only [Flag.moment_top]; rfl

lemma Follows.moment (h : Follows tail P) (u : V.Sub) :
    P.moment u = avg (fun i => (u ⊓ tail (frac i)).dim - wish i * u.dim) := by
  rw [Flag.moment,h.lift _ (by simp)]
  simp only [inf_top_eq]

def kernel (i j : (grid G).cell) :=
  if (grid G).right j ≤ (grid G).right i then wish i else wish j

def edge (i : (grid G).cell) :=
  avg (fun j => kernel i j - wish j * wish i)

def spread (G : Scale) := avg (@edge G)

@[legal] lemma legal_kernel : Legal (@kernel G) := by unfold kernel; legal

@[legal] lemma legal_edge : Legal (@edge G) := by unfold edge; legal

lemma Fair.corner (h : Fair tail P) (i j) :
    (tail (frac i) ⊓ tail (frac j)).dim = kernel i j * V.dim := by
  unfold kernel
  split
  case isTrue e =>
    rw [inf_of_le_left,h.bell]
    simpa only [h.right] using P.antitone e
  case isFalse e =>
    rw [inf_of_le_right,h.bell]
    simpa only [h.right] using P.antitone (le_of_not_ge e)

lemma Fair.profile (h : Fair tail P) (i) :
    Stairs.profile tail P i = edge i * V.dim := by
  rw [Stairs.profile,h.tr,mul_zero,sub_zero,h.toFollows.moment,edge,
    ←avg_mul (fun j => kernel i j - wish j * wish i) _]
  congr 1
  funext j
  rw [h.corner,h.bell]
  ring

lemma Fair.spread (h : Fair tail P) :
    P.pair P = Stairs.spread G * V.dim := by
  rw [h.toFollows.pair,Stairs.spread,←avg_mul edge _]
  exact congrArg avg (funext h.profile)

end OAI.NumberTheory.RankCircuits.Stairs
