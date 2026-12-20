/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.TrayProducts

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

open scoped Classical
variable {I I₁ I₂ : Type}

lemma mem_offRange [Fintype I] {f : I₁ ↪ I} {i : I} :
    i ∈ offRange f ↔ i ∉ Set.range f := by simp [offRange]

lemma offRange_empty [Fintype I] {f : I₁ ↪ I} (h : Function.Surjective f) :
    offRange f = ∅ :=
  Finset.filter_eq_empty_iff.mpr (fun i _ hi => hi (h i))

lemma Split.offRange_left [Fintype I] [Fintype I₂] {f : I₁ ↪ I} {g : I₂ ↪ I}
    (h : Split f g) : offRange f = Finset.univ.map g := by
  ext i
  simp only [offRange, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hne; exact (h.cover i).resolve_left hne
  · rintro ⟨j,rfl⟩ ⟨k,he⟩
    exact h.disj k j he

variable {A : Atom I} {A₁ : Atom I₁} {A₂ : Atom I₂} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}

namespace AtomEmb
variable [Finite I₁]

def coloredEmb (e : AtomEmb f₁ A₁ A) : AtomEmb f₁ e.colored A :=
  ⟨e.spr, e.ind, e.cols, e.verts, e.edges⟩

lemma colored_preserving (e : AtomEmb f₁ A₁ A) : e.coloredEmb.Preserving :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {e : AtomEmb f₁ A₁ A}

lemma Full.colored (h : e.Full) : e.coloredEmb.Full :=
  ⟨h.spr, h.ind⟩

lemma Preserving.tintEq (h : e.Preserving) : e.spr.trans A.tint = A₁.tint :=
  Function.Embedding.ext h.tint

lemma Preserving.inkEq (h : e.Preserving) : e.ind.trans A.ink = A₁.ink :=
  Function.Embedding.ext h.ink

end AtomEmb

namespace Kit
variable (s : Kit) [Fintype I] [Fintype I₁] [Fintype I₂]
variable {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A}

lemma panelRest_full (h : e₁.Full) : s.panelRest e₁ = 1 := by
  rw [panelRest, offRange_empty h.spr, offRange_empty h.ind, plateOn, trayOn,
    Finset.ten_empty, Finset.ten_empty, mul_one]

variable [s.PlugLaw]

lemma anc_apart_offRange (t : I ↪ ℕ) (f : I₁ ↪ I) :
    (s.anc (f.trans t)).Apart (s.ancOn t (offRange f)) := by
  kit_apart
  rename_i i _ j hj
  intro h
  exact mem_offRange.mp hj ⟨i, t.injective h⟩

lemma panel_apart_rest (h : e₁.Preserving) :
    (s.panel A₁).Apart (s.panelRest e₁) := by
  kit_apart
  · rename_i i _ j hj
    intro hij
    exact mem_offRange.mp hj ⟨i, A.tint.injective ((h.tint i).trans hij)⟩
  · rename_i i _ j hj
    intro hij
    exact mem_offRange.mp hj ⟨i, A.ink.injective ((h.ink i).trans hij)⟩

lemma board_apart_rest (t : I ↪ ℕ) (h : e₁.Preserving) :
    (s.board (f₁.trans t) A₁).Apart (s.boardRest t e₁) := by
  rw [board, boardRest]
  apply Ob.Apart.mul_left
  · exact (s.anc_apart_offRange ..).mul_right (by kit_apart)
  · apply Ob.Apart.mul_right
    · kit_apart
    · exact s.panel_apart_rest h

lemma panel_emb (h : e₁.Preserving) :
    s.panel A = s.panel A₁ * s.panelRest e₁ := by
  have hp := s.plate_emb A.tint e₁.pins
  change _ = s.plate _ (e₁.spr.trans A.tint) * _ at hp
  rw [h.tintEq] at hp
  rw [panel, hp, s.tray_emb e₁ h.ink, panel, panelRest]
  apply Commute.mul_mul_mul_comm
  apply Ob.Apart.commute
  kit_apart

lemma board_emb (t : I ↪ ℕ) (h : e₁.Preserving) :
    s.board t A = s.board (f₁.trans t) A₁ * s.boardRest t e₁ := by
  rw [board, s.anc_emb _ f₁, s.panel_emb h, board, boardRest]
  apply Commute.mul_mul_mul_comm
  apply Ob.Apart.commute
  kit_apart

lemma panel_full (h : e₁.Full) (p : e₁.Preserving) : s.panel A = s.panel A₁ := by
  rw [s.panel_emb p, s.panelRest_full h, mul_one]

lemma board_full (t : I ↪ ℕ) (hf : Function.Surjective f₁)
    (h : e₁.Full) (p : e₁.Preserving) :
    s.board t A = s.board (f₁.trans t) A₁ := by
  rw [board, s.anc_surj t f₁ hf, s.panel_full h p]
  rfl

lemma board_full_colored (t : I ↪ ℕ) (hf : Function.Surjective f₁) (h : e₁.Full) :
    s.board (f₁.trans t) e₁.colored = s.board t A :=
  (s.board_full t hf h.colored e₁.colored_preserving).symm

lemma boardMap_full (t₁ : I₁ ↪ ℕ) (t : I ↪ ℕ) (hf : Function.Surjective f₁)
    (h : e₁.Full) :
    s.boardMap t₁ t e₁ :ₒ s.board t₁ A₁ ⟶ s.board t A := by
  have hm := s.boardMap_on t₁ t e₁
  rw [s.board_full_colored t hf h] at hm
  exact hm

omit [Fintype I] in
lemma panelMap_preserving (p : e₁.Preserving) :
    s.panelMap e₁ = (s.panel A₁).id := by
  rw [panelMap, p.tintEq, p.inkEq, s.panelRetag_self]

/-! ## Splits -/

omit [Fintype I₁] in
lemma ancOn_split (t : I ↪ ℕ) (h : Split f₁ f₂) :
    s.ancOn t (offRange f₁) = s.anc (f₂.trans t) := by
  rw [h.offRange_left, ancOn]
  unfold anc
  refine Finset.ten_map_embedding f₂ _ ?_ (fun _ _ => rfl)
  intro i j hij
  apply Ob.Apart.commute
  kit_apart
  exact t.injective.ne hij

lemma panelRest_split (h : AuxSplit e₁ e₂) (p₂ : e₂.Preserving) :
    s.panelRest e₁ = s.panel A₂ := by
  rw [panelRest, panel, h.spr.offRange_left, h.ind.offRange_left]
  apply congrArg₂
  · unfold plateOn plate pinWindows
    refine Finset.ten_map_embedding e₂.spr _ (s.commutePin A.tint _) ?_
    intro j _
    rw [p₂.tint, e₂.sprPlug]
  · unfold trayOn tray
    refine Finset.ten_map_embedding e₂.ind _ (s.commuteTrayFull _) ?_
    intro k _
    rw [p₂.ink, e₂.verts, s.full_map]

lemma boardRest_split (t : I ↪ ℕ) (ha : Split f₁ f₂) (h : AuxSplit e₁ e₂)
    (p₂ : e₂.Preserving) :
    s.boardRest t e₁ = s.board (f₂.trans t) A₂ := by
  rw [boardRest, board, s.ancOn_split t ha, s.panelRest_split h p₂]

lemma panel_split (h : AuxSplit e₁ e₂) (p₁ : e₁.Preserving) (p₂ : e₂.Preserving) :
    s.panel A = s.panel A₁ * s.panel A₂ := by
  rw [s.panel_emb p₁, s.panelRest_split h p₂]

lemma board_split (t : I ↪ ℕ) (ha : Split f₁ f₂) (h : AuxSplit e₁ e₂)
    (p₁ : e₁.Preserving) (p₂ : e₂.Preserving) :
    s.board t A = s.board (f₁.trans t) A₁ * s.board (f₂.trans t) A₂ := by
  rw [s.board_emb t p₁, s.boardRest_split t ha h p₂]

lemma panelRetag_split (c d) (h : AuxSplit e₁ e₂)
    (p₁ : e₁.Preserving) (p₂ : e₂.Preserving) :
    s.panelRetag A c d =
      s.panelRetag A₁ (e₁.spr.trans c) (e₁.ind.trans d) *
      s.panelRetag A₂ (e₂.spr.trans c) (e₂.ind.trans d) := by
  have hp := s.plateRetag_split A.tint c e₁.pins e₂.pins h.spr
  change _ =
    s.plateRetag _ (e₁.spr.trans A.tint) (e₁.spr.trans c) *
    s.plateRetag _ (e₂.spr.trans A.tint) (e₂.spr.trans c) at hp
  rw [p₁.tintEq, p₂.tintEq] at hp
  unfold panelRetag
  rw [hp, s.trayRetag_split d e₁ e₂ h.ind p₁.ink p₂.ink]
  apply Commute.mul_mul_mul_comm
  apply Arr.commute_of_apart
  · rw [src_plateRetag, src_trayRetag]
    exact s.plate_apart_tray ..
  · rw [tgt_plateRetag, tgt_trayRetag]
    exact s.plate_apart_tray ..

/-! ## Retagging along chains -/

variable {J : Type} {B : Atom J} {g : I ↪ J}

lemma panelMap_split (e : AtomEmb g A B) (h : AuxSplit e₁ e₂)
    (p₁ : e₁.Preserving) (p₂ : e₂.Preserving) :
    s.panelMap e =
      s.panelMap (e₁.trans e) * s.panelMap (e₂.trans e) :=
  s.panelRetag_split (e.spr.trans B.tint) (e.ind.trans B.ink) h p₁ p₂

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
