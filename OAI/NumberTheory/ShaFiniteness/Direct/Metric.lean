/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# The subspace of block-split flags

The lattice map from the product of block intervals is an embedding.
The corresponding subspace is the product of the spaces of flags on
the block intervals. Hence metric formulas and flag calculus for mixing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
open Set (Iic)
open scoped unitInterval

universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι)

/-- Product lattice for split cuts. -/
abbrev Product := WProd (fun i => Iic (b.block i)) fun _ => ⟨1, one_pos⟩

/-- Include split cuts. -/
def assembleCut (A : b.Product) : L := ⨆ i, (A i : L)

lemma assembleCut_eq_glue (A : b.Product) : b.assembleCut A = b.glue fun i => A i :=
  iSup_congr fun i => (inf_eq_right.mpr (A i).property).symm

lemma split_assembleCut (A : b.Product) : b.Split (b.assembleCut A) := by
  rw [assembleCut_eq_glue]
  apply split_glue

lemma block_inf_assembleCut (i : ι) (A : b.Product) : b.block i ⊓ b.assembleCut A = A i := by
  rw [assembleCut_eq_glue, block_inf_glue]
  exact inf_eq_right.mpr (A i).property

lemma embed_assembleCut : Embed 1 b.assembleCut where
  nonneg := zero_le_one
  top := b.cover
  mono _ _ h := iSup_mono fun i => h i
  len_eq A := by
    rw [assembleCut, b.len_iSup fun i => (A i).property, WProd.len_eq]
    simp [len_Iic]
  inf A B := (b.iSup_inf (fun i => (A i).property) (fun i => (B i).property)).symm

variable [FlagTheory.{u}]

/-- Include product flags. -/
def incl (x : F b.Product) : F L := pushF b.assembleCut x

lemma cut_incl (x : F b.Product) (t : ℝ) :
    cut (b.incl x) t = b.assembleCut (cut x t) :=
  b.embed_assembleCut.toPush.cut_push x t

lemma fits_incl (x : F b.Product) : b.Fits (b.incl x) := by
  intro t
  rw [cut_incl]
  apply split_assembleCut

@[simp] lemma restr_incl (i : ι) (x : F b.Product) :
    restr (b.block i) (b.incl x) = WProd.get x i := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_incl, block_inf_assembleCut, WProd.cut_get]

@[simp] lemma restr_mix (x : ι → F L) (i : ι) :
    restr (b.block i) (b.mix x) = restr (b.block i) (x i) := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_mix, block_inf_glue, coe_cut_restr]

@[simp] lemma restr_flag (s : ι → ℝ) (i : ι) :
    restr (b.block i) (b.flag s) = anchor (s i) := by
  simp [flag]

lemma Fits.le_iff {b : Blocks L ι} {x y} (hx : b.Fits x) :
    x ≤ y ↔ ∀ i, restr (b.block i) x ≤ restr (b.block i) y := by
  refine ⟨fun h i => monotone_restr _ h, fun h => le_iff_cut.mpr fun t =>
    (hx t).le_iff.mpr fun i => ?_⟩
  rw [← coe_cut_restr, ← coe_cut_restr]
  exact cut_mono (h i) t

lemma Fits.ext_restr {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i, restr (b.block i) x = restr (b.block i) y) : x = y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma incl_join (x : ι → F L) :
    b.incl (WProd.join fun i => restr (b.block i) (x i)) = b.mix x :=
  (b.fits_incl _).ext_restr (b.fits_mix _) fun i => by simp

lemma Fits.exists_incl {b : Blocks L ι} {x} (hx : b.Fits x) :
    ∃ x', b.incl x' = x :=
  ⟨_, (b.incl_join _).trans hx.mix_const⟩

section
variable {b} {x y : F L}

lemma Fits.size_sq (hx : b.Fits x) :
    size x ^ 2 = ∑ i, size (restr (b.block i) x) ^ 2 := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.size_push_sq x).trans (one_mul _)).trans ?_
  simpa using WProd.size_sq_get x

lemma Fits.cadd (hx : b.Fits x) (hy : b.Fits y) : b.Fits (cadd x y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (cadd x y) = cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  apply fits_incl

lemma Fits.restr_cadd (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (OAI.NumberTheory.HeckeWeil.AR.cadd x y) = OAI.NumberTheory.HeckeWeil.AR.cadd (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (OAI.NumberTheory.HeckeWeil.AR.cadd x y) = OAI.NumberTheory.HeckeWeil.AR.cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  simp

end

lemma mix_cadd {x y : ι → F L} (hx : ∀ i, b.Fits (x i)) (hy : ∀ i, b.Fits (y i)) :
    b.mix (fun i => cadd (x i) (y i)) = cadd (b.mix x) (b.mix y) := by
  refine (b.fits_mix _).ext_restr ((b.fits_mix _).cadd (b.fits_mix _)) fun i => ?_
  simp only [(b.fits_mix _).restr_cadd (b.fits_mix _), restr_mix, (hx i).restr_cadd (hy i)]

lemma size_flag_sq (s : ι → ℝ) :
    size (b.flag s) ^ 2 = ∑ i, len (b.block i) * s i ^ 2 := by
  rw [(b.fits_flag _).size_sq]
  simp [size_sq_anchor, rate_F, total_Iic]

end OAI.NumberTheory.ShaFiniteness.Blocks
