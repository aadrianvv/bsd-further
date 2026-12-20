/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tuple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

def RSpace.prod (U V : RSpace) : RSpace where
  carrier := U.carrier × V.carrier
  live x := U.live (fun i => (x i).1) ∧ V.live (fun i => (x i).2)
  pull f h hf := ⟨U.pull f h.1 hf,V.pull f h.2 hf⟩
  split p _ l r := ⟨U.split p l.1 r.1,V.split p l.2 r.2⟩

instance {α : Type u} {β : Type v} {U V : RSpace} [RLaw α U] [RLaw β V] :
    RLaw (α × β) (U.prod V) :=
  ⟨fun x => (RLaw.mark x.1,RLaw.mark x.2)⟩

section
variable {I : Obj.{3}}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]

@[rich] theorem Richly.pair {a : ∀ i, α i} {b : ∀ i, β i} (ha : Richly a) (hb : Richly b) :
    Richly (fun i => (a i, b i)) := ⟨by rich,ha.live,hb.live⟩

variable {x : ∀ i, α i × β i}

@[rich] theorem Richly.fst (hx : Richly x) : Richly (fun i => (x i).1) :=
  ⟨by rich,hx.live.1⟩

@[rich] theorem Richly.snd (hx : Richly x) : Richly (fun i => (x i).2) :=
  ⟨by rich,hx.live.2⟩

end

variable {I : Obj}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]

theorem TokenRack.legal_get (a : TokenRack α) : Legal a.get := by
  legal_intro P r hr t ht
  exact plot_iff_legal.mpr (a.rich _ _ hr.internal ht.internal).legal

@[rich_reduce] def SendsRich (f : ∀ i, α i → β i) :=
  ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ x : ∀ j, α (r j), Richly x →
    Richly (fun j => f (r j) (x j))

def TokenRack.image (a : TokenRack α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i)) : TokenRack β where
  T := a.T
  ne := a.ne
  get i t := f i (a.get i t)
  rich _ _ hr ht := hf _ _ hr _ (a.rich _ _ hr ht)
  surj i := (s i).comp (a.surj i)

theorem Minted.image (a : Minted α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i))
    (l : ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ y : ∀ j, β (r j), Richly y →
      ∃ x : ∀ j, α (r j), Richly x ∧ y = fun j => f (r j) (x j)) :
    Minted β := by
  obtain ⟨t⟩ := a
  refine ⟨t.image f hf s, ?_⟩
  intro J r y hr hy
  obtain ⟨x,hx,rfl⟩ := l J r hr y hy
  obtain ⟨_,h,rfl⟩ := t.lift _ _ hr hx
  exact ⟨_,h,rfl⟩

theorem Minted.retract (a : Minted α) (f : ∀ i, α i → β i) (g : ∀ i, β i → α i)
    (hf : SendsRich f) (hg : SendsRich g) (e : ∀ i y, f i (g i y) = y) : Minted β :=
  a.image f hf (fun i y => ⟨_,e i y⟩)
    fun _ _ hr _ hy => ⟨_,hg _ _ hr _ hy,funext fun _ => (e _ _).symm⟩

def TokenRack.prod (a : TokenRack α) (b : TokenRack β) : TokenRack (fun i => α i × β i) where
  T := a.T ×ᵢ b.T
  ne := ⟨ipair a.ne.some b.ne.some⟩
  get i t := (a.get i (ifst t),b.get i (isnd t))
  rich := by intros; rich

  surj := by
    rintro i ⟨x,y⟩
    obtain ⟨t,rfl⟩ := a.surj i x
    obtain ⟨s,rfl⟩ := b.surj i y
    exact ⟨ipair t s, by simp⟩

theorem Stocked.prod (a : Stocked α) (b : Stocked β) : Stocked (fun i => α i × β i) :=
  let ⟨a⟩ := a; let ⟨b⟩ := b; ⟨a.prod b⟩

end OAI.NumberTheory.RankCircuits.NSA
