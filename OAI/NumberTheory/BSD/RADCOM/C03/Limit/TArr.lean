/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinkOps

/-!
# Arrows on torsion links
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink

theorem p_on (x : L.TLink) : ∀ᶠ i in U, x.p i :ₒ x.num.src i ⟶ x.src i :=
  x.frac.host.mono fun _ hi => hi.2.1

theorem q_on (x : L.TLink) : x.q :ₒ x.num.tgt ⟶ x.tgt := x.frac.on

variable {x y z w : L.TLink} {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
variable {A : ∀ i, (W i).C.Cut} {B : V.C.Cut} {a b : L.BLink}
variable [L.FractionLaws]

theorem Arr.src (h : x.Arr y f f') : f'.src = x.tgt := h.on.src
theorem Arr.tgt (h : x.Arr y f f') : f'.tgt = y.tgt := h.on.tgt

section
variable [L.ArrowLaws]

theorem arr_self (x y : L.TLink) (h : ∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i) :
    x.Arr y f (x.arr y f) :=
  Classical.epsilon_spec (ArrowLaws.total x y h)

namespace Arr

theorem map (h : x.Arr y f f') (k : x.Cut A B) :
    y.Cut (fun i => (f i).map (A i)) (f'.map B) :=
  ArrowLaws.map h k

theorem comap (h : x.Arr y f f') (k : y.Cut A B) :
    x.Cut (fun i => (f i).comap (A i)) (f'.comap B) :=
  ArrowLaws.comap h k

theorem comp (h : y.Arr z g g') (k : x.Arr y f f') :
    x.Arr z (fun i => g i ⊚ f i) (g' ⊚ f') :=
  ArrowLaws.comp h k

theorem plus (h : x.Arr y f f') (k : z.Arr w g g') :
    (x.plus z).Arr (y.plus w) (fun i => f i ⊞ g i) (f' ⊞ g') :=
  ArrowLaws.plus h k

theorem mulRight (h : x.Arr y f f') (k : a.Arr b g g') :
    (x.mulRight a).Arr (y.mulRight b) (fun i => f i * g i) (f' * g') :=
  ArrowLaws.mul_right h k

end Arr

end
variable [L.CutLaws]

namespace Arr

theorem unique (h : x.Arr y f f') (k : x.Arr y f g') : f' = g' :=
  (Sheet.Arr.graph_inj (h.on.par k.on)).mp (h.graph.unique k.graph)

theorem congr (h : x.Arr y f f') (e : ∀ᶠ i in U, f i = g i) : x.Arr y g f' :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.on,
   h.graph.congr (e.mono fun _ hi => congrArg _ hi)⟩

theorem eq_of (h : x.Arr y f f') (k : x.Arr y g g') (e : ∀ᶠ i in U, f i = g i) :
    f' = g' :=
  (h.congr e).unique k

theorem eq (h : x.Arr y f f') : x.arr y f = f' :=
  h.unique (Classical.epsilon_spec ⟨_,h⟩) |>.symm

theorem square (m : x.num.Arr y.num f f')
    (p : ∀ᶠ i in U, (g i :ₒ x.src i ⟶ y.src i) ∧ g i ⊚ x.p i = y.p i ⊚ f i)
    (on : g' :ₒ x.tgt ⟶ y.tgt) (q : g' ⊚ x.q = y.q ⊚ f') :
    x.Arr y g g' :=
  CutLaws.square m p on q

open Sheet.Arr

theorem id (x : L.TLink) : x.Arr x (fun i => (x.src i).id) x.tgt.id := by
  refine square (BLink.Arr.id x.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on] with i h
    exact ⟨⟨rfl,rfl⟩, by rw [id_comp h.tgt, comp_id h.src]⟩
  · rw [id_comp x.q_on.tgt, comp_id x.q_on.src]

section
variable [∀ i, (W i).Strict] [V.Strict]

theorem fst (x y : L.TLink) :
    (x.plus y).Arr x (fun i => (x.src i).fst (y.src i)) (x.tgt.fst y.tgt) := by
  refine square (BLink.Arr.fst x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, fst_plus hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, fst_plus x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem snd (x y : L.TLink) :
    (x.plus y).Arr y (fun i => (x.src i).snd (y.src i)) (x.tgt.snd y.tgt) := by
  refine square (BLink.Arr.snd x.num y.num) ?_ ⟨rfl,rfl⟩ ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rw [p_plus, snd_plus hx.tgt hy.tgt, hx.src, hy.src]
  · rw [q_plus, snd_plus x.q_on.tgt y.q_on.tgt, x.q_on.src, y.q_on.src]

theorem swap (x y : L.TLink) :
    (x * y).Arr (y * x) (fun i => (x.src i).swap (y.src i)) (x.tgt.swap y.tgt) := by
  refine square (BLink.Arr.swap x.num y.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on,y.p_on] with i hx hy
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx hy⟩
  · exact Ob.swap_nat_on x.q_on y.q_on

theorem swapLeft (a : L.BLink) (x : L.TLink) :
    (x.mulLeft a).Arr (x.mulRight a)
      (fun i => (a.src i).swap (x.src i)) (a.tgt.swap x.tgt) := by
  refine square (BLink.Arr.swap a x.num) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on ⟨rfl,rfl⟩ hx⟩
  · exact Ob.swap_nat_on ⟨rfl,rfl⟩ x.q_on

theorem swapRight (x : L.TLink) (a : L.BLink) :
    (x.mulRight a).Arr (x.mulLeft a)
      (fun i => (x.src i).swap (a.src i)) (x.tgt.swap a.tgt) := by
  refine square (BLink.Arr.swap x.num a) ?_ (Ob.swap_on ..) ?_
  · filter_upwards [x.p_on] with i hx
    exact ⟨Ob.swap_on .., Ob.swap_nat_on hx ⟨rfl,rfl⟩⟩
  · exact Ob.swap_nat_on x.q_on ⟨rfl,rfl⟩

end

variable [L.ArrowLaws]

section
variable [∀ i, (W i).Strict] [V.Strict]

end

theorem im (h : x.Arr y f f') : y.Cut (fun i => (f i).im) f'.im := by
  rw [← map_full h.src]
  exact (h.map (Cut.full _)).congr (h.host.mono fun _ hi => map_full hi.src)

theorem ker (h : x.Arr y f f') : x.Cut (fun i => (f i).ker) f'.ker :=
  h.comap (Cut.bot _)

theorem of_epi (k : x.Arr y g g') (m : g'.Epi)
    (host : ∀ᶠ i in U, f i :ₒ y.src i ⟶ z.src i)
    (on : f' :ₒ y.tgt ⟶ z.tgt)
    (h : x.Arr z (fun i => f i ⊚ g i) (f' ⊚ g')) :
    y.Arr z f f' := by
  obtain ⟨u,t⟩ := ArrowLaws.total y z host
  have := m.cancel (k.tgt.trans t.src.symm) (k.tgt.trans on.src.symm) ((t.comp k).unique h)
  rwa [← this]

end Arr

end TLink
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
