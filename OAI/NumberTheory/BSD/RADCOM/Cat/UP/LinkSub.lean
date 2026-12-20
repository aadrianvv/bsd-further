/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSelect
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Subquotients on ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
open Ob Sheet.Arr

variable [F.Total] [F.PP]

theorem exists_mono (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), f i :ₒ X i ⟶ l.src i)
    (ha : a :ₒ x ⟶ l.tgt)
    (ef : ∀ᶠ i in (U : Filter _), (f i).Mono) (ea : a.Mono)
    (im : l.cut (fun i => (f i).im) = a.im) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ m.Arr l f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on hx l.fits hf
  have onF : UP.arr U f :ₒ UP.ob U X ⟶ l.toLink.src := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.im, UP.cut_im fits] at im
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_mono onF.tgt ha.tgt (UP.arr_mono fits ef) ea
    im (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.src).symm, rfl, t.trans ha.src, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e

theorem exists_epi (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), f i :ₒ l.src i ⟶ X i)
    (ha : a :ₒ l.tgt ⟶ x)
    (ef : ∀ᶠ i in (U : Filter _), (f i).Epi) (ea : a.Epi)
    (ker : l.cut (fun i => (f i).ker) = a.ker) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ l.Arr m f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on l.fits hx hf
  have onF : UP.arr U f :ₒ l.toLink.src ⟶ UP.ob U X := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.ker, UP.cut_ker fits] at ker
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_epi onF.src ha.src (UP.arr_epi fits ef) ea
    ker (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.tgt).symm, rfl, t.trans ha.tgt, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e

section
variable [∀ i, (C i).Reg] [D.Reg]

theorem exists_sub (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).sub (A i)) ∧ m.tgt = l.tgt.sub (l.cut A) ∧
      m.Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) := by
  apply exists_mono _ (.of_forall fun _ => incl_on ..) (incl_on ..)
    (.of_forall fun _ => mono_incl ..) (mono_incl ..)
  simp only [im_incl_inf, cut_inf, cut_full]

def sub (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_sub l A)

@[simp, wt] theorem src_sub (l : F.UPLink) (A) :
    (l.sub A).src = fun i => (l.src i).sub (A i) := rfl

@[simp, wt] theorem tgt_sub (l : F.UPLink) (A) :
    (l.sub A).tgt = l.tgt.sub (l.cut A) := rfl

theorem Arr.incl (l : F.UPLink) (A) :
    (l.sub A).Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) :=
  select_spec (exists_sub l A)

end

section
variable [∀ i, (C i).Coker] [D.Coker]

theorem exists_quot (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).quot (A i)) ∧ m.tgt = l.tgt.quot (l.cut A) ∧
      l.Arr m (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) := by
  apply exists_epi _ (.of_forall fun _ => proj_on ..) (proj_on ..)
    (.of_forall fun _ => epi_proj ..) (epi_proj ..)
  simp only [ker_proj_inf, cut_inf, cut_full]

def quot (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_quot l A)

@[simp, wt] theorem src_quot (l : F.UPLink) (A) :
    (l.quot A).src = fun i => (l.src i).quot (A i) := rfl

@[simp, wt] theorem tgt_quot (l : F.UPLink) (A) :
    (l.quot A).tgt = l.tgt.quot (l.cut A) := rfl

theorem Arr.proj (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.Arr (l.quot A) (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) :=
  select_spec (exists_quot l A)

end

variable [∀ i, (C i).Ab] [D.Ab]

def cell (l : F.UPLink) (A B : ∀ i, (C i).Cut) : F.UPLink :=
  (l.sub B).quot (fun i => ((l.src i).incl (B i)).comap (A i))

@[simp, wt] theorem src_cell (l : F.UPLink) (A B) :
    (l.cell A B).src = fun i => (l.src i).cell (A i) (B i) := rfl

@[simp, wt] theorem tgt_cell (l : F.UPLink) (A B) :
    (l.cell A B).tgt = l.tgt.cell (l.cut A) (l.cut B) := by
  rw [cell, tgt_quot, (Arr.incl l B).cut_comap]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
