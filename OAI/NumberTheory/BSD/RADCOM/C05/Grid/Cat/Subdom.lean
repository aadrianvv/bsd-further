/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape

/-! Shape domain inclusions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

variable {k : Kinds} {s t : Shape k}

theorem dom_le_all (s : Shape k) (rw : Bool) : s.dom rw ≤ s.all rw where
  toSubdom := le_refl (s.wall rw)
  allows := id
  node n := n.face

theorem dom_le_real (s : Shape k) (rw : Bool) : s.dom rw ≤ s.dom true where
  toSubdom := s.wall_le_real rw
  allows := id
  node := id

end OAI.NumberTheory.BSD.RADCOM.C05.Shape
