/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-! Tower renaming API. -/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.BSD.RADCOM.Tower

lemma color_fixColor (f : ℕ → ℕ) (i) :
    color (fixColor f i) = color i := by
  unfold fixColor
  split
  · assumption
  · rfl

variable {T : Tower} [T.BasicLaws]
variable {W V : HMat ℕ} {I J : Finset ℕ} {s t : T.A} {f g : ℕ → ℕ}

private lemma ren_pull_fix {P : QMat ℕ ℕ} (hp : P.Allowed)
    (f : ℕ → ℕ) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR (fixColor f)) s := by
  obtain ⟨I,hI⟩ := P.exists_cols
  apply ren_eq_of_eventually
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [T.pull_pull (.selectOn (fun i _ => color_fixColor f i)) hp,
    ← (hI.mono hJ).renR_eq]

lemma ren_pull_on {P : QMat ℕ ℕ} (hp : P.Allowed) (hI : P.Cols I)
    (hf : ∀ i ∈ I, color (f i) = color i) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR f) s := by
  have he : P.renR (fixColor f) = P.renR f :=
    hI.renR_congr (fun i hi => by simp [fixColor, hf i hi])
  rw [T.ren_pull_fix hp, he]

lemma ren_eq_fix (hs : s ∈ T.H W) (hI : W.On I) (f : ℕ → ℕ) :
    T.ren f s = T.pull (.selectOn I (fixColor f)) s := by
  have hren := T.ren_pull_fix (.diagId I) f s
  rw [T.pull_diagId hI hs, (QMat.cols_diagId I).renR_eq,
    (QMat.rows_selectOn I _).diagId_mul] at hren
  exact hren

lemma ren_eq (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) :
    T.ren f s = T.pull (.selectOn I f) s := by
  have he : Set.EqOn (fixColor f) f I :=
    fun i hi => by simp [fixColor, hf i hi]
  rw [T.ren_eq_fix hs hI, QMat.selectOn_congr he]

lemma ren_congr (hs : s ∈ T.H W) (hI : W.On I) (he : Set.EqOn f g I) :
    T.ren f s = T.ren g s := by
  have he' : Set.EqOn (fixColor f) (fixColor g) I := by
    intro i hi
    simp only [fixColor, he hi]
  rw [T.ren_eq_fix hs hI, T.ren_eq_fix hs hI, QMat.selectOn_congr he']

lemma ren_mem_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) := by
  rw [T.ren_eq hs hI hf, hI.ren_eq]
  exact T.pull_mem (.selectOn hf) hs

lemma ren_mem (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) :=
  let ⟨_,hI⟩ := W.exists_on; T.ren_mem_on hs hI (fun i _ => hf i)

lemma ren_id (hs : s ∈ T.H W) : T.ren id s = s := by
  obtain ⟨I,hI⟩ := W.exists_on
  rw [T.ren_eq (f := id) hs hI (fun _ _ => rfl), QMat.selectOn_id, T.pull_diagId hI hs]

lemma ren_ren_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i)
    (hg : ∀ i ∈ I, color (g (f i)) = color (f i)) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s := by
  have hg' : ∀ j ∈ I.image f, color (g j) = color j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hg i hi
  have hgf : ∀ i ∈ I, color ((g ∘ f) i) = color i :=
    fun i hi => (hg i hi).trans (hf i hi)
  have hm : Set.MapsTo f I (I.image f) :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [T.ren_eq hs hI hf, T.ren_eq (f := g ∘ f) hs hI hgf,
    T.ren_pull_on (.selectOn hf) (QMat.cols_selectOn hm) hg',
    (QMat.cols_selectOn hm).renR_eq, QMat.selectOn_mul hm]

lemma ren_ren (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) (hg : ∀ j, color (g j) = color j) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s :=
  let ⟨_,hI⟩ := W.exists_on
  T.ren_ren_on hs hI (fun i _ => hf i) (fun _ _ => hg _)

lemma ren_mul (hs : s ∈ T.H W) (ht : t ∈ T.H V) (f : ℕ → ℕ) :
    T.ren f (s*t) = T.ren f s * T.ren f t := by
  obtain ⟨I,hW,hV⟩ := (W.eventually_on.and V.eventually_on).exists
  rw [T.ren_eq_fix (T.mul_mem hs ht) (hW.add hV),
    T.ren_eq_fix hs hW, T.ren_eq_fix ht hV, map_mul]

@[simp] lemma ren_one (f : ℕ → ℕ) : T.ren f 1 = 1 := by
  rw [T.ren_eq_fix T.one_mem (HMat.on_zero ∅), map_one]

end OAI.NumberTheory.BSD.RADCOM.Tower
