/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeColor
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.MaskRank

/-!
# Parts of shapes, pairings and reference change

* Changing reference (same underlying region) leaves geometry unchanged
  except for multiplying capacities by a common positive factor.
* Resolve a shape as direct sum of two parts by kind; split all faces and
  widths accordingly. Orthogonality.
* Adding pairings (off-diagonal forms).
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {k : Kinds} {s t u v : Shape k} {c d rw : Bool}
  {F G P : Face} {A B : HMat ℕ} {x : QRow ℕ}

namespace Shape

theorem fits_iff_strict : s.Fits t ↔ s.I.Strict t.I := by
  constructor
  · intro h
    obtain ⟨r, hr, hle⟩ := HMat.exists_le_smul_of_rowLE t.nonneg h
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    simpa only [inv_smul_smul₀ hr.ne'] using
      smul_le_smul_of_nonneg_left hle (inv_pos.mpr hr).le
  · rintro ⟨r,hr,hle⟩
    apply HMat.rowLE_of_le_smul s.nonneg (c := r⁻¹)
    simpa only [inv_smul_smul₀ hr.ne'] using
      smul_le_smul_of_nonneg_left hle (inv_pos.mpr hr).le

namespace Same

theorem fits (h : s.Same t) : s.Fits t := h.1
theorem strict (h : s.Same t) : s.I.Strict t.I := fits_iff_strict.mp h.1

@[refl, simp] theorem refl (s : Shape k) : s.Same s := ⟨.refl _, .refl _⟩

theorem of_eq (h : s = t) : s.Same t := h ▸ refl _

@[symm] theorem symm (h : s.Same t) : t.Same s := ⟨h.2,h.1⟩

theorem trans (h : s.Same t) (g : t.Same u) : s.Same u :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

instance : Trans (Same (k := k)) Same Same := ⟨trans⟩

theorem add (h : s.Same t) (g : u.Same v) : (s+u).Same (t+v) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem dim (h : s.Same t) : s.dim = t.dim :=
  h.1.dim_le.antisymm h.2.dim_le

theorem rowSpace (h : s.Same t) : s.I.mat.rowSpace = t.I.mat.rowSpace :=
  h.1.space_le.antisymm h.2.space_le

theorem valid (h : s.Same t) : s.Valid rw A ↔ t.Valid rw A :=
  ⟨fun ha => ha.mono h.1, fun ha => ha.mono h.2⟩

theorem allows (h : s.Same t) : s.Allows A ↔ t.Allows A :=
  ⟨fun ha => ha.mono h.1, fun ha => ha.mono h.2⟩

theorem ray (h : s.Same t) : s.Ray x ↔ t.Ray x :=
  ⟨fun hx => hx.mono h.1, fun hx => hx.mono h.2⟩

theorem wall (h : s.Same t) (rw) : s.wall rw = t.wall rw := by
  unfold Shape.wall
  exact
    congr (congr (congrArg WallDom.mk (funext fun _ => propext h.valid))
      (funext fun _ => propext h.ray)) rfl

theorem face (h : s.Same t) : s.IsFace F ↔ t.IsFace F :=
  ⟨fun hf => hf.mono_fits h.1, fun hf => hf.mono_fits h.2⟩

theorem node (h : s.Same t) : s.Node F ↔ t.Node F :=
  ⟨fun hf => ⟨h.face.mp hf.face, by rw [← h.dim]; exact hf.le⟩,
   fun hf => ⟨h.face.mpr hf.face, by rw [h.dim]; exact hf.le⟩⟩

theorem point (h : s.Same t) : s.Point F ↔ t.Point F :=
  ⟨fun hf => ⟨h.face.mp hf.face, by rw [← h.dim]; exact hf.card⟩,
   fun hf => ⟨h.face.mpr hf.face, by rw [h.dim]; exact hf.card⟩⟩


theorem apart (h : s.Same t) (g : u.Same v) : s.Apart u ↔ t.Apart v := by
  unfold Apart
  rw [h.rowSpace, g.rowSpace]

theorem relDelta_pos (h : s.Same t) : 0 < s.I.relDelta t.I :=
  (HMat.relDelta_pos s.nonneg h.2).mpr h.strict

theorem cap (h : s.Same t) (hf : s.IsFace F) (A) :
    s.cap F A = s.I.relDelta t.I * t.cap F A :=
  hf.isCost.capacity_change_ref t.nonneg h.rowSpace _

theorem cap_pos (h : s.Same t) (hf : s.IsFace F) :
    0 < s.cap F A ↔ 0 < t.cap F A := by
  rw [h.cap hf, mul_pos_iff_of_pos_left h.relDelta_pos]

theorem cap_empty_pos (h : s.Same t) : 0 < s.cap ∅ t.I :=
  (h.cap_pos s.face_empty).mpr t.face_empty.cap_self_pos

theorem relDelta (h : s.Same t) (A) :
    s.I.relDelta A = s.I.relDelta t.I * t.I.relDelta A := by
  simpa only [cap_empty] using h.cap s.face_empty A

end Same

theorem Fits.same (h : s.Fits t) (hd : t.dim ≤ s.dim) : s.Same t :=
  ⟨h,h.symm_of_dim_le hd⟩

theorem Valid.exists_same (ha : s.Valid false A) (hp : s.I.Strict A) :
    ∃ t, s.Same t ∧ t.I = A :=
  ⟨⟨A, hp.nonneg s.nonneg, ha.width⟩, ⟨fits_iff_strict.mpr hp, ha.rowLE⟩, rfl⟩

/-! ## Pairings -/

namespace Pairing

theorem zero : s.Pairing 0 := ⟨QMat.zero_rowLE _, fun _ => HMat.onSet_zero _⟩

theorem add (ha : s.Pairing A) (hb : s.Pairing B) : s.Pairing (A+B) :=
  ⟨ha.rowLE.add hb.rowLE, fun _ => by
    rw [HMat.onSet_add, ha.onSet_eq_zero, hb.onSet_eq_zero, add_zero]⟩

theorem mono (ha : s.Pairing A) (h : s.Fits t) : t.Pairing A :=
  ⟨ha.rowLE.trans h, ha.onSet_eq_zero⟩

theorem add_add (ha : s.Pairing A) (hb : t.Pairing B) : (s+t).Pairing (A+B) :=
  (ha.mono (fits_add_left ..)).add (hb.mono (fits_add_right ..))

end Pairing

theorem Same.pairing (h : s.Same t) : s.Pairing A ↔ t.Pairing A :=
  ⟨fun ha => ha.mono h.1, fun ha => ha.mono h.2⟩

/-! ## Parts of widths -/

theorem part_fits (s : Shape k) (c) : (s.part c).Fits s :=
  s.width.onSet_rowLE _

theorem Fits.part (h : s.Fits t) (c) : (s.part c).Fits (t.part c) :=
  t.width.rowLE_onSet h _

theorem Same.part (h : s.Same t) (c) : (s.part c).Same (t.part c) :=
  ⟨h.1.part _, h.2.part _⟩

theorem Apart.part (h : s.Apart t) (c) : (s.part c).Apart (t.part c) :=
  h.mono_fits (part_fits ..) (part_fits ..)

theorem Valid.onSet (ha : s.Valid rw A) (c) :
    (s.part c).Valid rw (A.onSet (k ⁻¹' {c})) :=
  ⟨s.width.rowLE_onSet ha.rowLE _, ha.width.onSet _⟩

theorem Valid.add_onSet (ha : s.Valid rw A) (c) :
    A.onSet (k ⁻¹' {c}) + A.onSet (k ⁻¹' {!c}) = A := by
  cases c
  · exact ha.width.add_onSet_bool
  · exact (add_comm ..).trans ha.width.add_onSet_bool

theorem Valid.add_parts (ha : (s.part c).Valid rw A) (hb : (s.part (!c)).Valid rw B) :
    s.Valid rw (A+B) := part_add_part_not s c ▸ ha.add_add hb

namespace Mono

theorem onSet_I (h : s.Mono c) : s.I.onSet (k ⁻¹' {c}) = s.I :=
  congrArg I h

theorem apart (h : s.Mono c) (g : t.Mono d) (hne : c ≠ d) : s.Apart t := by
  rw [← h.part_eq, ← g.part_eq]
  exact HMat.disjoint_rowSpace_onSet _ _ (.preimage k (Set.disjoint_singleton.mpr hne))

theorem onSet (h : s.Mono c) (ha : s.Valid rw A) : A.onSet (k ⁻¹' {c}) = A :=
  HMat.onSet_eq_of_rowLE h.onSet_I ha.rowLE

theorem onSet_not (h : s.Mono c) (ha : s.Valid rw A) : A.onSet (k ⁻¹' {!c}) = 0 := by
  have := ha.add_onSet c
  rwa [h.onSet ha, add_eq_left] at this

theorem rayKind (h : s.Mono c) (hx : s.Ray x) : k.rayKind x = c :=
  Kinds.rayKind_eq hx.ne (HMat.colsOn_eq_of_rowLE h.onSet_I hx.rowLE)

theorem facePart (h : s.Mono c) (hf : s.IsFace F) : k.facePart c F = F :=
  (k.facePart_eq_self ..).mpr fun _ hw => h.rayKind (hf.step hw).ray

theorem facePart_not (h : s.Mono c) (hf : s.IsFace F) : k.facePart (!c) F = ∅ := by
  have d := k.facePart_disjoint c F F
  rw [h.facePart hf] at d
  exact bot_unique (d (k.facePart_subset ..) le_rfl)

end Mono

theorem apart_parts (s : Shape k) (c) : (s.part c).Apart (s.part (!c)) :=
  (s.mono_part _).apart (s.mono_part _) (by cases c <;> decide)

theorem dim_parts (s : Shape k) (c) :
    (s.part c).dim + (s.part (!c)).dim = s.dim := by
  rw [← (s.apart_parts c).dim_add, part_add_part_not]

end Shape

namespace Kinds

theorem part_coord (k : Kinds) (p) (c) :
    (k.coord p).part c = k.coord (k.part c p) := by
  classical
  apply Shape.I_injective
  rw [Shape.I_part, I_coord, I_coord]
  apply HMat.mat_injective
  refine QMat.ext fun i j => ?_
  rw [HMat.onSet_apply, HMat.mat_diagId, HMat.mat_diagId, QMat.diagId_apply, QMat.diagId_apply]
  obtain rfl|hne := eq_or_ne i j
  · by_cases h : k i = c <;> simp [mem_part,h]
  · simp [hne]

end Kinds

namespace Shape

/-! ## Parts of faces -/

theorem Ray.part (h : s.Ray x) : (s.part (k.rayKind x)).Ray x :=
  ⟨by simpa only [h.ray.colsOn_rayKind, I_part] using
    s.width.colsOn_rowLE h.rowLE {k.rayKind x}, h.ray⟩

theorem Step.part {w} (h : s.Step rw w) : (s.part (k.rayKind w.v)).Step rw w :=
  ⟨Ray.part h.ray,h.scalar,h.nonneg⟩

theorem IsFace.part (h : s.IsFace F) (c) : (s.part c).IsFace (k.facePart c F) := by
  have h0 := h.subset (k.facePart_subset c F)
  refine ⟨fun w hw => ?_, h0.pos, h0.rank⟩
  obtain ⟨hwf, rfl⟩ := (k.mem_facePart ..).mp hw
  exact (h.step' hwf).part

theorem card_facePart_add (k : Kinds) (c F) :
    (k.facePart c F).card + (k.facePart (!c) F).card = F.card := by
  classical
  rw [← Finset.card_union_of_disjoint (k.facePart_disjoint ..), k.facePart_union_facePart]

theorem Point.part (h : s.Point F) (c) : (s.part c).Point (k.facePart c F) :=
  ⟨h.face.part _, (h.face.part c).card_le.antisymm <| by
    have := (h.face.part (!c)).card_le
    have := card_facePart_add k c F
    have := dim_parts s c
    have := h.card
    omega⟩

theorem Node.part (h : s.Node F) (c) : (s.part c).Node (k.facePart c F) :=
  ⟨h.face.part _, by
    have := (h.face.part (!c)).card_le
    have := card_facePart_add k c F
    have := dim_parts s c
    have := h.le
    omega⟩

theorem Node.point_part_or (h : s.Node F) (c) :
    (s.part c).Point (k.facePart c F) ∨ (s.part (!c)).Point (k.facePart (!c) F) := by
  rcases (h.part c).cases with hc|hc
  · exact .inl hc
  rcases (h.part (!c)).cases with hd|hd
  · exact .inr hd
  have := card_facePart_add k c F
  have := dim_parts s c
  have := h.le
  have := hc.card
  have := hd.card
  omega

theorem Node.exists_point_part (h : s.Node F) :
    ∃ c, (s.part c).Point (k.facePart c F) :=
  (h.point_part_or false).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem cost_facePart_add (k : Kinds) (c F) :
    (k.facePart c F).cost + (k.facePart (!c) F).cost = F.cost := by
  classical
  rw [← Face.cost_union (k.facePart_disjoint ..), k.facePart_union_facePart]

theorem Valid.onSet_parts_left (ha : (s.part c).Valid rw A)
    (hb : (s.part (!c)).Valid rw B) :
    (A+B).onSet (k ⁻¹' {c}) = A := by
  have := (mono_part ..).onSet_not hb
  rw [Bool.not_not] at this
  rw [HMat.onSet_add, (mono_part ..).onSet ha, this, add_zero]

theorem IsFace.cost_part (h : s.IsFace F) (c) :
    (k.facePart c F).cost = F.cost.onSet (k ⁻¹' {c}) :=
  (cost_facePart_add k c F) ▸ ((h.part c).valid_cost.onSet_parts_left
    (h.part (!c)).valid_cost).symm

theorem IsFace.tle_part (h : s.IsFace F) (g : F.cost.TLe A B) (c) :
    (k.facePart c F).cost.TLe (A.onSet (k ⁻¹' {c})) (B.onSet (k ⁻¹' {c})) := by
  intro y hy
  rw [HMat.quad_onSet, HMat.quad_onSet]
  apply g
  rwa [QMat.mul_rowsOn, ← h.valid_cost.width.onSet_eq_colsOn, ← h.cost_part]

theorem IsFace.teq_part (h : s.IsFace F) (g : F.cost.TEq A B) (c) :
    (k.facePart c F).cost.TEq (A.onSet (k ⁻¹' {c})) (B.onSet (k ⁻¹' {c})) :=
  (h.tle_part g.tle c).antisymm (h.tle_part g.symm.tle c)

theorem Critical.part (h : s.Critical F P A) (c) :
    (s.part c).Critical (k.facePart c F) (k.facePart c P) (A.onSet (k ⁻¹' {c})) :=
  ⟨h.point.part _, k.facePart_mono _ h.subset, by
    rw [h.point.face.cost_part]
    exact h.face.teq_part h.teq c⟩


section
variable [DecidableEq (Wall ℤ)]

theorem Point.parts (h : (s.part c).Point F) (g : (s.part (!c)).Point G) :
    s.Point (F ∪ G) :=
  part_add_part_not s c ▸ (s.apart_parts c).point h g

theorem IsFace.parts_left (h : (s.part c).IsFace F) (g : (s.part (!c)).IsFace G) :
    k.facePart c (F ∪ G) = F := by
  have := (mono_part ..).facePart_not g
  rw [Bool.not_not] at this
  rw [k.facePart_union, (mono_part ..).facePart h, this, Finset.union_empty]

theorem IsFace.parts_right (h : (s.part c).IsFace F) (g : (s.part (!c)).IsFace G) :
    k.facePart (!c) (F ∪ G) = G := by
  rw [k.facePart_union, (mono_part ..).facePart_not h, (mono_part ..).facePart g,
    Finset.empty_union]

theorem Large.parts {Q} (h : (s.part c).Large F P A)
    (g : (s.part (!c)).Large G Q B) :
    s.Large (F ∪ G) (P ∪ Q) (A+B) :=
  part_add_part_not s c ▸ (s.apart_parts c).large h g

theorem Critical.parts {Q} (h : (s.part c).Critical F P A)
    (g : (s.part (!c)).Critical G Q B) :
    s.Critical (F ∪ G) (P ∪ Q) (A+B) :=
  part_add_part_not s c ▸ (s.apart_parts c).critical h g


end

section Capacity

theorem IsFace.cap_parts [DecidableEq (Wall ℤ)] {rw' : Bool}
    (hf : (s.part c).IsFace F) (hg : (s.part (!c)).IsFace G)
    (ha : (s.part c).Valid rw A) (hb : (s.part (!c)).Valid rw' B) :
    s.cap (F ∪ G) (A+B) = (s.part c).cap F A * (s.part (!c)).cap G B := by
  simpa only [part_add_part_not] using (s.apart_parts c).cap_union hf hg ha hb

theorem Valid.cap_empty_parts {rw' : Bool} (ha : (s.part c).Valid rw A)
    (hb : (s.part (!c)).Valid rw' B) :
    s.cap ∅ (A+B) = (s.part c).cap ∅ A * (s.part (!c)).cap ∅ B := by
  classical
  simpa only [Finset.empty_union] using (face_empty _).cap_parts (face_empty _) ha hb

end Capacity

/-! ## Orthogonality -/

theorem Pairing.ortho_part (h : s.Pairing A) (hf : (s.part c).Point F) : F.Ortho A := by
  intro y hy
  have he : s.I.mat * y = s.I.mat * y.rowsOn (k ⁻¹' {!c}) := by
    rw [QMat.mul_rowsOn, ← s.width.onSet_eq_colsOn, ← I_part]
    conv_lhs => rw [← part_add_part_not s c, I_add]
    rw [HMat.mat_add, QMat.add_mul, hf.rowLE.mul_eq_zero hy, zero_add]
  rw [HMat.quad_eq_support h.rowLE he, ← HMat.quad_onSet, h.onSet_eq_zero]

theorem Node.ortho (hn : s.Node F) (h : s.Pairing A) : F.Ortho A := by
  obtain ⟨c,hc⟩ := hn.exists_point_part
  exact (h.ortho_part hc).mono (hn.face.subset_rowLE (k.facePart_subset ..))

theorem IsFace.ortho_of_subset (hg : s.IsFace G) (le : F ⊆ G) (ho : F.Ortho A) :
    G.Ortho A := ho.mono (hg.subset_rowLE le)

theorem IsFace.ortho_union [DecidableEq (Wall ℤ)] (h : s.IsFace (F ∪ G))
    (hf : F.Ortho A) (hg : G.Ortho B) : (F ∪ G).Ortho (A+B) := by
  simpa only [Face.Ortho, add_zero] using
    (h.ortho_of_subset Finset.subset_union_left hf).add
      (h.ortho_of_subset Finset.subset_union_right hg)

end Shape
end OAI.NumberTheory.BSD.RADCOM.C05
