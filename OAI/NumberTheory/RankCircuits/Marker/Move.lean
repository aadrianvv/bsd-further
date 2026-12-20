/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank: payload action.
public import OAI.NumberTheory.RankCircuits.Marker.Packet
public import OAI.NumberTheory.RankCircuits.Marker.Col
public import OAI.NumberTheory.RankCircuits.Grid.GL
public import OAI.NumberTheory.RankCircuits.Freeze.Tile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

structure PaintedPerm (T G : Type*) where
  perm : Equiv.Perm T
  paint : T → G

namespace PaintedPerm

variable {T G : Type*} [Group G]

instance : One (PaintedPerm T G) := ⟨⟨1, fun _ => 1⟩⟩
instance : Mul (PaintedPerm T G) :=
  ⟨fun s t => ⟨s.perm * t.perm, fun b => s.paint (t.perm b) * t.paint b⟩⟩
instance : Inv (PaintedPerm T G) :=
  ⟨fun s => ⟨s.perm⁻¹, fun b => (s.paint (s.perm⁻¹ b))⁻¹⟩⟩

omit [Group G] in
theorem ext {s t : (PaintedPerm T G)} (h : s.perm = t.perm) (hp : ∀ b, s.paint b = t.paint b) :
    s = t := by cases s; cases t; exact congr (congrArg _ h) (funext hp)

theorem paint_one (b : T) : (1 : PaintedPerm T G).paint b = 1 := rfl
theorem paint_mul (s t : PaintedPerm T G) (b : T) :
    (s*t).paint b = s.paint (t.perm b) * t.paint b := rfl

instance : Group (PaintedPerm T G) where
  one_mul _ := ext rfl fun _ => by rw [paint_mul,paint_one,one_mul]
  mul_one _ := ext rfl fun _ => by rw [paint_mul,paint_one,mul_one]; rfl
  mul_assoc _ _ _ := ext rfl fun _ => by simp only [paint_mul,mul_assoc]; rfl
  inv_mul_cancel s := ext (inv_mul_cancel s.perm) fun b => by
    change (s.paint (s.perm⁻¹ (s.perm b)))⁻¹ * s.paint b = 1
    simp

end PaintedPerm

abbrev Rack.Move (r : Rack) := PaintedPerm r.Tile r.Paint

@[internal] def Move : Obj := ★[r := rack](r.Move)

instance : One Move := ⟨★(1)⟩
instance : Mul Move := ⟨fun s t => ★(s*t)⟩
instance : Inv Move := ⟨fun s => ★(s⁻¹)⟩

/-- Powers not defined for transfer. -/
instance : Group Move where
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  mul_assoc := by standardize; exact mul_assoc
  inv_mul_cancel := by standardize; exact inv_mul_cancel

variable (E : Env) (s t : Move) (b : Tile)

@[internal] def moveTile : HPerm Tile := ★(s.perm)

@[internal] def moveBend : HGL Marker ℤ := ★((s.paint b).bend)

@[internal] def moveDelta : HMatrix Marker Bit ℤ := ★((s.paint b).delta)

@[internal] def moveMat : HGL Col ℤ := ★((s.paint b).mat)

@[simp] theorem moveTile_one : moveTile 1 = 1 := by standardize; rfl
theorem moveTile_mul : moveTile (s*t) = moveTile s * moveTile t := by standardize; rfl
@[simp] theorem moveTile_inv : moveTile (s⁻¹) = (moveTile s)⁻¹ := by standardize; rfl

@[simp] theorem moveMat_one : moveMat 1 b = 1 := by standardize; exact Payload.mat_one

theorem moveMat_mul : moveMat (s*t) b = moveMat s (moveTile t b) * moveMat t b := by
  standardize; rw [PaintedPerm.paint_mul,Payload.mat_mul]

/-- Build a move. -/
@[internal] def move (p : HPerm Tile) (a : Tile ⟶ᵢ HGL Marker ℤ)
    (d : Tile ⟶ᵢ HMatrix Marker Bit ℤ) : Move :=
  ★(⟨p, fun b => ⟨a b,d b⟩⟩)

section
variable (p : HPerm Tile) (a : Tile ⟶ᵢ HGL Marker ℤ) (d : Tile ⟶ᵢ HMatrix Marker Bit ℤ)

@[simp] theorem moveTile_move : moveTile (move p a d) = p := by standardize; rfl
@[simp] theorem moveBend_move : moveBend (move p a d) b = a b := by standardize; rfl
@[simp] theorem moveDelta_move : moveDelta (move p a d) b = d b := by standardize; rfl
end

@[internal] def moveCell : HPerm (Cell E) :=
  ★[u := job E](Rack.paintCell u (s.paint b))

@[internal] def movePacket : HPerm (Packet E) :=
  ★[u := job E](Rack.paintPacket u (s.paint b))

variable {E}

@[simp] theorem bits_movePacket (v : Packet E) :
    bits (movePacket E s b v) = bits v := by standardize; rfl

@[simp] theorem letters_movePacket (v : Packet E) :
    letters (movePacket E s b v) = letters v := by standardize; rfl

end OAI.NumberTheory.RankCircuits.Igneous
