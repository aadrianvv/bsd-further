/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Backpost.Nearest
public import OAI.NumberTheory.RankCircuits.Backpost.Couples

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Embeds

open NSA

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}
  {f : V.Pt → W.Pt}

/-- Graph tickets with zero cost. -/
def track (h : Embeds f) : Track V W where
  Ticket x y c := f x = y ∧ c = 0
  nonneg e := e.2.ge
  zero := ⟨h.zero,rfl⟩
  shift := by rintro x _ _ ⟨rfl,rfl⟩ a; exact ⟨h.shift x a,rfl⟩
  add := by
    rintro x _ _ y _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨0,⟨h.add x y,rfl⟩,by simp⟩
  scale := by rintro x _ _ ⟨rfl,rfl⟩ a _; exact ⟨h.smul x a,mul_zero _⟩
  sort := by
    rintro x _ _ y _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨0,0,⟨h.inf x y,rfl⟩,⟨h.sup x y,rfl⟩,le_rfl⟩
  owe_zero := by rintro x _ _ y _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩; exact (h.owe ..).symm

theorem straight_best (h : Embeds f) (x) : h.track.Best x x (f x) 0 where
  ticket := ⟨rfl,rfl⟩
  le := by
    rintro _ _ _ ⟨rfl,rfl⟩
    rw [x.d_self]; cash

variable [A.BoxCompact]

theorem toward_best (h : Embeds f) (hf : Regular f) (y : W.Pt) :
    h.track.symm.Best y (f (h.nearest hf y)) (h.nearest hf y) 0 where
  ticket := ⟨rfl,rfl⟩
  le := by
    rintro _ x _ ⟨rfl,rfl⟩
    cash [h.nearest_gap hf y x,y.d_comm (f x)]

/-- Tube to the range of a regular embedding of a box compact arena. -/
def tube (h : Embeds f) (hf : Regular f) : Tube V W where
  toTrack := h.track
  forward _ x lx :=
    ⟨x,fun i => f (x i),fun _ => 0,lx,legal_fun (fun _ _ j => hf.legal.map (lx.map j)),by legal,fun _ => h.straight_best _⟩
  backward _ y ly :=
    ⟨fun i => f (h.nearest hf (y i)),fun i => h.nearest hf (y i),fun _ => 0,
      legal_fun (fun _ _ _ => (h.rangeEnvelope hf).lp.map (by legal)),
      legal_fun (fun _ _ _ => (legal_nearest h hf).map (by legal)),
      by legal,fun _ => h.toward_best hf _⟩
  pays _ x _ _ _ _ p := by
    have k i := (p i).unique (h.straight_best _)
    simp only [fun i => (k i).1, fun i => (k i).2.2, Pt.d_self]
    rich
  pays' I y hy _ _ _ p := by
    have k i := (p i).unique (h.toward_best hf _)
    simp only [fun i => (k i).1, fun i => (k i).2.2]
    exact (h.rangeEnvelope hf).penalty I y hy

variable (h : Embeds f) (hf : Regular f)

theorem tube_couples {i : V.Aut} {j : W.Aut} (e : ∀ x, f (i x) = j (f x)) :
    (h.tube hf).Couples i j := by
  intro x y c
  change (f (i x) = j y ∧ _) ↔ (_ ∧ _)
  rw [e,j.inj]

end OAI.NumberTheory.RankCircuits.Arena.Embeds
