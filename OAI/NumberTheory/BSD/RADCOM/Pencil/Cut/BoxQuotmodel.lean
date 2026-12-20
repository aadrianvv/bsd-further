/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Product cuts through quotient models

For quotients that admit exact product, the product of projection maps
is epic everywhere. Its kernel is thus a flat cut.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet}
variable {F F' G G' H K : Pen T C} {X Y : HMat ℕ → C.Cut} {a b : HMat ℕ → C.Arr}

/-- A presentation on the same support and domain. -/
structure Quotmodel (F : Pen T C) (X : HMat ℕ → C.Cut) (G : Pen T C)
    (a : HMat ℕ → C.Arr) : Prop extends F.SameFrame G, F.Presents X G a

lemma Stable.quotmodel [C.Coker] (h : F.Stable X) :
    F.Quotmodel X (F.quot X) (F.proj X) :=
  ⟨⟨rfl,rfl⟩, h.presents⟩

lemma quotmodel_bot (F : Pen T C) : F.Quotmodel ⊥ F F.id :=
  ⟨⟨rfl,rfl⟩, .refl .., fun _ => Ob.epi_id _, fun _ => Ob.ker_id _⟩

lemma Quotmodel.congr (h : F.Quotmodel X G a) (he : F.dom.EqOn X Y) :
    F.Quotmodel Y G a :=
  ⟨h.toSameFrame, h.congr_cut he⟩

lemma Quotmodel.toFlatCut (h : F.Quotmodel X G a) (hf : F.Ex) (hg : G.Lex) :
    F.FlatCut X :=
  (h.flatCut_ker_of_epi (fun _ => h.epi) hf hg h.dom.subset).congr
    (fun _ hu => h.ker hu)

lemma Quotmodel.iso [C.Coker] (h : F.Quotmodel X G a) :
    ∃ f, (F.quot X).IsoOn G f F.dom ∧ ∀ u ∈ F.dom, f u ⊚ F.proj X u = a u :=
  h.stable.presents.compare h.toPresents

/-- Conclusion for crossed cuts: flat extension and description of
the quotient. -/
structure BoxQuotmodel (H : Pen T C) (D E : Set (HMat ℕ)) (Z : HMat ℕ → C.Cut)
    (R : HMat ℕ → HMat ℕ → C.Cut) (K : Pen T C) (c : HMat ℕ → C.Arr) :
    Prop extends H.FlatBoxCut D E Z R, H.Quotmodel Z K c

variable [C.Tensor] [C.Rectangle]

lemma crossCut_bot_right (H F G : Pen T C) (X) :
    H.crossCut F G X ⊥ = H.cylR F G X := by
  simp only [crossCut, cylR, productCut, Pi.bot_apply, Ob.cross_bot_right, full]

variable [T.Laws] [Laws] [C.Reg] [C.RightExact]

lemma Product.boxQuotmodel
    (p : H.Product F G) (q : K.Product F' G')
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (ha : F.Quotmodel X F' a) (hb : G.Quotmodel Y G' b) :
    H.BoxQuotmodel F.dom G.dom (H.crossCut F G X Y)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v))
      K (H.jointMap K F G F' G' a b) := by
  let c := H.jointMap K F G F' G' a b
  have sf := ha.prod hb.toSameFrame p q
  obtain ⟨hc,he⟩ := p.jointMap_on q df dg ha.toSameFrame hb.toSameFrame hh.toAct hk.toLex
    ha.toHomOn hb.toHomOn
  have m : H.Quotmodel (fun w => (c w).ker) K c := by
    refine ⟨sf, hc, ?_, fun _ => rfl⟩
    intro w hw
    refine q.epi_of_split (ha.domain df) (hb.domain dg) hk
      (hc.mono sf.dom.symm.subset) ?_ _ (sf.dom.subset hw)
    intro _ _ hu hv
    rw [he (ha.dom.symm.subset hu) (hb.dom.symm.subset hv)]
    exact (ha.epi (ha.dom.symm.subset hu)).mul (hb.epi (hb.dom.symm.subset hv))
  have l : H.FlatBoxCut F.dom G.dom (fun w => (c w).ker)
      (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v)) := by
    refine ⟨m.toFlatCut hh hk.toLex, ?_⟩
    intro _ _ hu hv
    dsimp only [c]
    rw [he hu hv, (ha.epi hu).ker_mul (hb.epi hv), ha.src hu, hb.src hv,
      ha.ker hu, hb.ker hv]
  exact ⟨p.flat_boxCut df dg hh.toAct l, m.congr (p.boxCut_eq df dg hh.toAct l.lex).symm⟩

variable [C.Coker]

lemma Product.cylR_quot
    (p : H.Product F G) (q : K.Product (F.quot X) G)
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hx : F.Stable X) :
    H.BoxQuotmodel F.dom G.dom (H.cylR F G X) (fun u v => X u * (G.obj v).full)
      K (H.jointMap K F G (F.quot X) G (F.proj X) G.id) := by
  simpa only [crossCut_bot_right, Pi.bot_apply, Ob.cross_bot_right] using
    p.boxQuotmodel q df dg hh hk hx.quotmodel G.quotmodel_bot

lemma Product.cylR_quot_iso
    (p : H.Product F G) (q : K.Product (F.quot X) G)
    (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
    (hh : H.Ex) (hk : K.Ex) (hx : F.Stable X) :
    ∃ f, (H.quot (H.cylR F G X)).IsoOn K f H.dom ∧
      ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom →
        f (u+v) ⊚ H.proj (H.cylR F G X) (u+v) = F.proj X u * (G.obj v).id := by
  obtain ⟨f,hf,he⟩ := (p.cylR_quot q df dg hh hk hx).iso
  refine ⟨f, hf, fun _ _ hu hv => (he _ (p.mem hu hv)).trans ?_⟩
  exact (p.jointMap_on q df dg ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hh.toAct hk.toLex hx.proj (.refl ..)).2 hu hv

end OAI.NumberTheory.BSD.RADCOM.Pen
