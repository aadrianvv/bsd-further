/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Flow.Rank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow} {A B : Type}

namespace Ctx

@[simp] theorem height_nil : (Ctx.nil F).height = 0 := by
  unfold height; exact Finset.sum_of_isEmpty _

@[simp] theorem height_prod (c c' : F.Ctx) :
    (c.prod c').height = c.height + c'.height := by
  rw [height, Fintype.sum_sum_type]; rfl

end Ctx

namespace Deck

/-! Entropy preorder -/

variable [AddCommGroup A] [AddCommGroup B]

/-- A preorder testing entropy after mapping and adding any noise. -/
instance : LE (Deck F A) :=
  ⟨fun x y ↦ ∀ ⦃B : Type⦄ [AddCommGroup B] (f : A →+ B) (z : Deck F B),
     (x.map f + z).ent ≤ (y.map f + z).ent⟩

instance : Preorder (Deck F A) where
  le_refl _ := fun ⦃_⦄ [_] _ _ ↦ le_rfl
  le_trans _ _ _ h k := fun ⦃_⦄ [_] f z ↦ (h f z).trans (k f z)

theorem ent_mono {x y : Deck F A} (h : x ≤ y) : x.ent ≤ y.ent := by
  simpa using h (.id A) 0

theorem map_mono (f : A →+ B) {x y : Deck F A} (h : x ≤ y) :
    x.map f ≤ y.map f := by
  intro _ _ g z
  rw [map_map, map_map]
  exact h _ z

instance : AddLeftMono (Deck F A) := by
  constructor
  intro w x y h
  change w + x ≤ w + y
  rw [add_comm w, add_comm w]
  intro _ _ f z
  rw [add_map, add_map, add_assoc, add_assoc]
  exact h _ _

@[simp] theorem nonneg [Laws F] (x : Deck F A) : 0 ≤ x := by
  intro _ _ f z
  rw [zero_map, zero_add]
  exact ent_le_add' ..

theorem mk_le [Laws F] {c c' : F.Ctx} {f : c.Ω → A} {f' : c'.Ω → A}
    (h : c.Dom f c' f') (s s') :
    mk c s f ≤ mk c' s' f' := by
  intro _ _ g z
  obtain ⟨d, r, k, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, add_mk, ent_mk, ent_mk]
  exact h.2 d (fun a b ↦ g a + k b)

end Deck

namespace Packet

variable (p : Packet F A)

/-- Deck from a packet, with start zero. -/
def deck : Deck F A := .mk (.single p.desk) 0 p.signal

theorem deck_fullAt : p.deck.FullAt 0 := ⟨_, _, p.inj, rfl⟩
theorem deck_full : p.deck.Full := p.deck_fullAt.full

@[simp] theorem ent_deck [Laws F] : p.deck.ent = F.e p.desk := by
  rw [deck, Deck.ent_mk, p.ent]

@[simp] theorem support_deck : p.deck.support = Set.range p.signal := rfl

def map (f : A → B) (inj : Function.Injective f) : Packet F B :=
  ⟨p.desk, f ∘ p.signal, inj.comp p.inj⟩

@[simp] theorem deck_map (f : A → B) (inj : Function.Injective f) :
    (p.map f inj).deck = p.deck.push f := rfl

end Packet
end OAI.NumberTheory.RankCircuits.Flow
