/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Lift prescribed generic slices

`exists_sliceLift`: any valid generic slice with regular endpoints lifts
(literal equality) on specified host. `Sat.ext`: unique saturated lift.

Also: change objects in a saturated slice; reflecting nested slicing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s t u : W.C.Slice} {f : W.C.Arr}

namespace Sat
variable (h : W.Sat s)
include h

theorem postHost (a : f.src = s.host) (m : f.Mono) (b : W.Bundle f.tgt)
    (c : W.Saturated f.tgt f.im) : W.Sat (s.postHost f) := by
  refine ⟨h.valid.postHost a m,b,h.obj,?_⟩
  rw [host_postHost,hi_postHost]
  exact h.hi.map_of_mono ⟨a,rfl⟩ m c

theorem postHost_iso (a : f.src = s.host) (i : f.Iso) : W.Sat (s.postHost f) := by
  refine h.postHost a i.mono ?_ ?_
  · exact h.host.of_iso ⟨a,rfl⟩ i
  · rw [i.epi.im]; wt

@[wt] theorem preMid (a : f.tgt = s.mid) (i : f.Iso) : W.Sat (s.preMid f) :=
  h.same (h.valid.same_preMid a i).symm

theorem eta_postHost (a : f.src = s.host) :
    W.η.slice (s.postHost f) = (W.η.slice s).postHost (W.η.arr f) :=
  W.η.slice_postHost h.valid (by wt) a (by wt)

theorem eta_preMid (a : f.tgt = s.mid) :
    W.η.slice (s.preMid f) = (W.η.slice s).preMid (W.η.arr f) :=
  W.η.slice_preMid h.valid (by wt) a (by wt)

variable [W.Strict]

/-- The saturated slice is determined by the host bundle and generic slice. -/
theorem ext (k : W.Sat t) (a : s.host = t.host) (e : W.η.slice s = W.η.slice t) :
    s = t := by
  obtain ⟨f,b,i,p⟩ := (h.same_of_eta k a (by rw [e]; exact k.eta.same)).exists_preMid
  have m : W.η.arr f = (W.η.ob t.mid).id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    rw [p,k.eta_preMid b.tgt] at e
    apply k.eta.mono.cancel (by wt) (by wt)
    rwₒ [Arr.comp_id]
    exact congrArg Slice.i e
  have n : f = t.mid.id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    have r : f = f.src.id :=
      Strict.compare i (by rw [m,b.src,q])
        (by rw [b.src]; exact fun z => (z h.mid).elim)
    have t := congrArg Arr.tgt r
    rw [b.tgt,Ob.tgt_id] at t
    rw [t]; exact r
  rw [p,n,k.valid.preMid_id]

variable {z : W.G.Slice}

end Sat

variable {z : W.G.Slice} {A : W.C.Ob} [W.Strict]

/-- Lift a generic slice (with regular endpoints) over the specified bundle. -/
def sliceLift (W : Coh) (A : W.C.Ob) (z : W.G.Slice) : W.C.Slice :=
  { (have : Nonempty W.C.Slice := ⟨A.whole⟩
     Classical.epsilon fun s => W.Sat s ∧ s.host = A ∧ W.η.slice s = z)
    with host := A }

omit [W.Strict] in
@[simp] theorem host_sliceLift : (W.sliceLift A z).host = A := rfl

end OAI.NumberTheory.BSD.RADCOM.Coh
