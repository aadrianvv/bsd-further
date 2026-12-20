/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Anchor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CohAffine
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Values
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Pencil modules in coherent categories

* The generic fibre; rank monotonicity.
* Bundle-valuedness.
* Regular cuts; propagation from cofinal widths (or a single width).
* Saturation of a lex cut, and saturated intervals.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {W : Coh} {F G : Pen T W.C}
variable {u v d : HMat ℕ} {D : Set (HMat ℕ)}

/-! ## Generic fibre -/

@[simp] lemma gen_supp (F : Pen T W.C) : F.gen.supp = F.supp := rfl
@[simp] lemma gen_dom (F : Pen T W.C) : F.gen.dom = F.dom := rfl
@[simp, wt] lemma gen_obj (F : Pen T W.C) (u) : F.gen.obj u = W.η.ob (F.obj u) := rfl
@[simp] lemma gen_map (F : Pen T W.C) (u v s) :
    F.gen.map u v s = W.η.arr (F.map u v s) := rfl

lemma Act.gen (h : F.Act) : F.gen.Act := h.pushT W.η

lemma Separated.gen (h : F.Separated) : F.gen.Separated := h.pushT W.η

lemma Lex.gen (h : F.Lex) : F.gen.Lex := h.pushT W.η

lemma Ex.gen (h : F.Ex) : F.gen.Ex := h.pushT W.η

lemma RawLex.gen (h : F.RawLex) : F.gen.RawLex := h.pushT W.η

lemma RawEx.gen (h : F.RawEx) : F.gen.RawEx := h.pushT W.η

lemma Linear.gen [W.C.Linear KB] [W.G.Linear KB] [W.η.Linear KB]
    (h : F.Linear) : F.gen.Linear := h.pushT W.η

lemma EqOn.gen (h : F.EqOn G D) : F.gen.EqOn G.gen D := h.push W.η

lemma HomOn.gen {a} (h : F.HomOn G a D) :
    F.gen.HomOn G.gen (fun u => W.η.arr (a u)) D := h.pushT W.η

lemma IsoOn.gen {a} (h : F.IsoOn G a D) :
    F.gen.IsoOn G.gen (fun u => W.η.arr (a u)) D := h.pushT W.η

lemma Hom.gen {a} (h : F.Hom G a) :
    F.gen.Hom G.gen (fun u => W.η.arr (a u)) := h.pushT W.η

lemma Iso.gen {a} (h : F.Iso G a) :
    F.gen.Iso G.gen (fun u => W.η.arr (a u)) := h.pushT W.η

lemma Stable.gen {U} (h : F.Stable U) :
    F.gen.Stable (fun u => W.η.cut (U u)) := h.pushT W.η

lemma LexCut.gen {U} (h : F.LexCut U) :
    F.gen.LexCut (fun u => W.η.cut (U u)) := h.pushT W.η

lemma FlatCut.gen {U} (h : F.FlatCut U) :
    F.gen.FlatCut (fun u => W.η.cut (U u)) := h.pushT W.η

lemma Separated.r_mono [Steps] [T.Laws] (h : F.Separated) :
    MonotoneOn (fun u => W.r (F.obj u)) F.dom :=
  h.gen.rank_mono F.gen.isLocal_loc

/-! ## Bundle-valuedness -/

lemma bundle_kClosed (W : Coh) : KClosed W.Bundle where
  zero := W.bundle_zero
  plus ha hb := W.bundle_plus.mpr ⟨ha,hb⟩
  kernel hm he hb _ := hb.of_mono ⟨rfl,he.1⟩ hm

namespace Bun

variable (h : F.Bun)
include h

lemma over (hd : D ⊆ F.dom) : (F.over D).Bun :=
  fun _ hu => h (hd hu)

lemma slice (S b) : (F.slice S b).Bun :=
  All.slice h S b

lemma pull (S P b) : (F.pull S P b).Bun :=
  All.pull h S P b

lemma sub (X) : (F.sub X).Bun :=
  fun _ hu => (h hu).sub _

end Bun

/-! ## Regular cuts -/

variable {X Y : HMat ℕ → W.G.Cut}

lemma Bun.regCut_bot (h : F.Bun) : F.RegCut ⊥ :=
  fun _ hu => (h hu).reg_bot

lemma Bun.regCut_full (h : F.Bun) : F.RegCut F.gen.full :=
  fun _ hu => (h hu).reg_full

namespace RegCut

variable (hx : F.RegCut X)
include hx

lemma bun : F.Bun := fun _ hu => (hx hu).bundle

lemma slice (S b) : (F.slice S b).RegCut (fun u => X (u+b)) :=
  fun _ hu => hx hu.2

lemma pull (S P b) : (F.pull S P b).RegCut (fun u => X (u.pull P+b)) :=
  fun _ hu => hx hu.2

lemma congr (he : Set.EqOn X Y F.dom) : F.RegCut Y := by
  intro u hu
  rw [← he hu]
  exact hx hu

lemma inf (hy : F.RegCut Y) : F.RegCut (X ⊓ Y) :=
  fun _ hu => (hx hu).inf (hy hu)

end RegCut

/-! ## Propagation -/

section

variable {C : Sheet} {P : Pen T C} {U : HMat ℕ → C.Cut} {s t : T.A}

lemma Stable.le_comap (h : P.Stable U) (hu : u ∈ P.dom) (hv : v ∈ P.dom)
    (hs : s ∈ T.H (v-u)) : U u ≤ (P.map u v s).comap (U v) :=
  fun _ hm => Arr.mem_comap.mpr
    ⟨by rw [src_map]; exact h.le hu hm, h.maps hu hv hs hm⟩

lemma LexCut.eq_comap (h : P.LexCut U) (hu : u ∈ P.dom) (hv : u+d ∈ P.dom)
    (hd : d.Step) (hp : T.Pencil d s t) :
    U u = (P.map u (u+d) s).comap (U (u+d)) ⊓ (P.map u (u+d) t).comap (U (u+d)) :=
  le_antisymm (le_inf (h.le_comap hu hv (hp.left_at _)) (h.le_comap hu hv (hp.right_at _)))
    (h.detect hu hv hd hp)

lemma FlatCut.eq_map (h : P.FlatCut U) (hu : u ∈ P.dom) (hv : u+d ∈ P.dom)
    (hw : u+d+d ∈ P.dom) (hd : d.Step) (hp : T.Pencil d s t) :
    U (u+d+d) = (P.map (u+d) (u+d+d) s).map (U (u+d)) ⊔
      (P.map (u+d) (u+d+d) t).map (U (u+d)) :=
  le_antisymm (h.generate hu hv hw hd hp)
    (sup_le (h.action hv hw (hp.left_at _)) (h.action hv hw (hp.right_at _)))

end

section

variable [Steps] [T.Laws] (h : Domain F.supp F.dom) (hb : F.Bun)
include h hb

lemma LexCut.reg_down (hx : F.gen.LexCut X)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    (hr : W.Reg (F.obj v) (X v)) : W.Reg (F.obj u) (X u) := by
  apply h.walk_down (P := fun w => W.Reg (F.obj w) (X w)) hu hv hle hr
  intro w hw d hon hd ih
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  rw [hx.eq_comap hw (h.add_step hw hon hd) hd hp]
  exact (ih.comap (hb hw) (F.map_on ..)).inf (ih.comap (hb hw) (F.map_on ..))

lemma FlatCut.reg_up (hx : F.gen.FlatCut X)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    (hr : W.Reg (F.obj u) (X u)) : W.Reg (F.obj v) (X v) := by
  apply h.walk (P := fun w => W.Reg (F.obj w) (X w)) hu hv hle hr
  intro w hw d hon hd ih
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hw' := h.add_step hw hon hd
  have hw'' := h.add_step hw' hon hd
  rw [hx.eq_map hw hw' hw'' hd hp]
  exact (ih.map (hb hw'') (F.map_on ..)).sup (ih.map (hb hw'') (F.map_on ..))

lemma LexCut.reg_cofinal (hx : F.gen.LexCut X)
    (hd : D ⊆ F.dom) (hc : Cofinal F.supp D) (hr : (F.over D).RegCut X) :
    F.RegCut X := by
  intro u hu
  obtain ⟨v,hv,_,hle⟩ := hc u (h.width hu)
  exact hx.reg_down h hb hu (hd hv) hle (hr hv)

lemma FlatCut.reg_all (hx : F.gen.FlatCut X)
    (hu : u ∈ F.dom) (hr : W.Reg (F.obj u) (X u)) : F.RegCut X := by
  intro v hv
  obtain ⟨w,hw,huw,hvw⟩ := h.exists_upper hu hv
  exact hx.reg_down h hb hv hw hvw (hx.reg_up h hb hu hw huw hr)

end

/-! ## Saturation -/

namespace RegCut

variable (hx : F.RegCut X)
include hx

lemma pre : (F.pre X).Bun := hx.bun.sub _

lemma post : (F.post X).Bun := fun _ hu => (hx hu).saturated.bundle

lemma satCell (Y) : (F.satCell X Y).Bun :=
  fun _ hu => ((hx hu).saturated.comap (F.incl_on (F.sat Y) _)).bundle

end RegCut

lemma Stable.sat (hx : F.gen.Stable X) (hr : F.RegCut X) :
    F.Stable (F.sat X) where
  le hu := (hr hu).sat_le
  action hu hv hs := (hr hu).map_sat_le (hr hv) (F.map_on ..) (hx.action hu hv hs)

lemma LexCut.sat (hx : F.gen.LexCut X) (hr : F.RegCut X) :
    F.LexCut (F.sat X) where
  toStable := hx.toStable.sat hr
  detect {u d s t} hu hv hd hp := by
    unfold Detect Pen.sat
    rw [hx.eq_comap hu hv hd hp, gen_map, gen_map,
      ((hr hv).comap (hr.bun hu) (F.map_on ..)).sat_inf
        ((hr hv).comap (hr.bun hu) (F.map_on ..)),
      (hr hv).sat_comap (F.map_on ..), (hr hv).sat_comap (F.map_on ..)]

variable [W.Strict]

end OAI.NumberTheory.BSD.RADCOM.Pen
