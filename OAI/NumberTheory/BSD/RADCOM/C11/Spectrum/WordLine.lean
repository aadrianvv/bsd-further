/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ThetaWord
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Manifold
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Gauss
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.KbI

/-!
# Theta lines on words

`markG` evaluates a Gaussian-integer channel on a tuple of moving points on M.
`pairMark` evaluates a pair of channels on the two columns.
`wordLine` interprets a theta-word: the line of the theta letter at a pair channel
is the pullback of theta along that pair mark.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open CategoryTheory AG AG.Space C11EC

variable {X Y : Space KB} {I J K : Type}

/-- A Gaussian integer acts on M-valued points by its endomorphism. -/
def rot : GaussianInt →+ ((X ⟶ M) →+ (X ⟶ M)) :=
  .mk' (fun z => .mk' (fun f => z.re • f + z.im • (f ≫ kbRootI.hom))
    (fun x y => by
      rw [kbRootI.additive.add_comp, smul_add, smul_add, add_add_add_comm]))
    (fun z w => AddMonoidHom.ext fun f => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        Zsqrtd.re_add, Zsqrtd.im_add]
      rw [add_smul, add_smul, add_add_add_comm])

theorem rot_apply (z : GaussianInt) (f : X ⟶ M) :
    rot z f = z.re • f + z.im • (f ≫ kbRootI.hom) := rfl

theorem comp_rot (x : Y ⟶ X) (z : GaussianInt) (f : X ⟶ M) :
    x ≫ rot z f = rot z (x ≫ f) := rfl

@[simp] theorem rot_intCast (n : ℤ) (f : X ⟶ M) : rot n f = n • f := by
  simp [rot_apply]

@[simp] theorem rot_one (f : X ⟶ M) : rot 1 f = f := by
  simp [rot_apply]

theorem rot_gi_mul (z : GaussianInt) (f : X ⟶ M) :
    rot (gi * z) f = rot z f ≫ kbRootI.hom := by
  simp [rot_apply, gi, kbRootI.additive.add_comp, kbRootI.additive.zsmul_comp,
    Category.assoc, add_comm]

variable [Fintype I]

/-- Channel evaluation, a Gaussian linear combination of M-valued points. -/
def markG : Channel I →+ ((I → (X ⟶ M)) →+ (X ⟶ M)) :=
  .mk' (fun a => .mk' (fun x => ∑ i, rot (a i) (x i))
    (fun x y => by simp [Finset.sum_add_distrib]))
    (fun a b => AddMonoidHom.ext fun x => by simp [Finset.sum_add_distrib])

theorem markG_apply (a : Channel I) (x : I → (X ⟶ M)) :
    markG a x = ∑ i, rot (a i) (x i) := rfl

theorem comp_markG (y : Y ⟶ X) (a : Channel I) (x : I → (X ⟶ M)) :
    y ≫ markG a x = markG a (fun i => y ≫ x i) := by
  simp [markG_apply, comp_rot]

theorem markG_ofInt (a : I → ℤ) (x : I → (X ⟶ M)) :
    markG (Channel.ofInt a) x = ∑ i, a i • x i := by
  simp [markG_apply]

theorem markG_gi_smul (a : Channel I) (x : I → (X ⟶ M)) :
    markG (gi • a) x = markG a x ≫ kbRootI.hom := by
  simp [markG_apply, rot_gi_mul, kbRootI.additive.sum_comp]

/-- Evaluation of a pair of channels (on the universal pair of columns). -/
def pairMark : PairChannel I →+ (mp (I × Fin 2) ⟶ M) :=
  .mk' (fun c => markG c.1 (fun i => axis (i, 0)) + markG c.2 (fun i => axis (i, 1)))
    (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]
      rw [add_add_add_comm])

theorem pairMark_apply (c : PairChannel I) :
    pairMark c =
      markG c.1 (fun i => axis (i, 0)) + markG c.2 (fun i => axis (i, 1)) := rfl

@[simp] theorem pairMark_left (a : Channel I) :
    pairMark (a, 0) = markG a (fun i => axis (i, 0)) := by
  simp [pairMark_apply]

@[simp] theorem pairMark_right (a : Channel I) :
    pairMark (0, a) = markG a (fun i => axis (i, 1)) := by
  simp [pairMark_apply]

/-- The geometric realization of a theta word. -/
def wordLine : ThetaWord I →+ Line (mp (I × Fin 2)) :=
  FreeAbelianGroup.lift (fun c => theta.pull (pairMark c))

@[simp] theorem wordLine_of (c : PairChannel I) :
    wordLine (FreeAbelianGroup.of c) = theta.pull (pairMark c) :=
  FreeAbelianGroup.lift_apply_of _ _

end OAI.NumberTheory.BSD.RADCOM.C11
