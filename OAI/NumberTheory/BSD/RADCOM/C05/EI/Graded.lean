/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-! Convenient forms of graded EI services. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
universe u

variable {B : Blocks} {v : Dims B} {e b : Euler v}

section Single
variable {L : Type u} [RankLat L] (d : Deg L (Form v))

variable {d}

theorem HasBonus.test (h : d.HasBonus e b) {X Y : Form v}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e X Y + b X Y ≤ Y.dot (d.fd (d.test X).opt) := by
  simpa using h (ι := Empty) (f := fun _ => 0) (by simp) (a := 0) le_rfl hX hY

end Single

section Product
variable {ι : Type*} [Fintype ι] {L : ι → Type u} [∀ i, RankLat (L i)]
    (w : ι → {r : ℝ // 0 < r}) (d : ∀ i, Deg (L i) (Form v))

theorem bonusEuler_symm : (bonusEuler w d).IsSymm :=
  .sum fun _ _ => .smul _ (.smul _ (Form.bonus_symm _ _))

theorem bonusEuler_sq (p q : Probe v) :
    bonusEuler w d p.sq q.sq =
      p.k q * ∑ i, (w i).1 * total (L i) * ((p.xy q).dot (d i).avg) ^ 2 := by
  simp only [bonusEuler, sum_apply, smul_apply,
    Form.bonus_probe, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Product

variable {L : Type u} [RankLat L] (d : Deg L (Form v)) (c : FChain L)

/-- Block correction from the means of chain layers. -/
def chainBonus : Euler v :=
  ∑ i, c.mass i • (d.means c i).bonus (d.means c i)

theorem chainBonus_eq :
    d.chainBonus c = bonusEuler (fun _ => ⟨1, one_pos⟩) (d.layerD c) := by
  simp only [bonusEuler, one_smul]; rfl

theorem chainBonus_sq (p q : Probe v) :
    d.chainBonus c p.sq q.sq =
      p.k q * ∑ i, c.mass i * ((p.xy q).dot (d.means c i)) ^ 2 := by
  rw [chainBonus_eq, bonusEuler_sq]
  simp only [one_mul]
  rfl

variable {d c} [GradedEI.{u}]

theorem EBase.grade_bonus (hd : d.EBase) (hc : d.ChainReg c) (h : (d.grade c).EIGood e) :
    (d.grade c).HasBonus e (d.chainBonus c) := by
  have base i : (d.layerD c i).EBase := ⟨hd.interval (hc.lo i), hc.hi i⟩
  rw [chainBonus_eq]
  intro ι _ f hf
  exact GradedEI.bonus (d := d.layerD c) (w := fun _ => ⟨1, one_pos⟩) base h hf

end OAI.NumberTheory.BSD.RADCOM.Deg
