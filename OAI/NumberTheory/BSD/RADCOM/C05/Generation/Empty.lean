/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded

/-!
# Empty-face system of a padded grid
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

variable {T : Tower} {C : Sheet} (Y : PadGrid T C)

/-- Tensor wall data on the empty face. -/
def empty : TensorWalls C where
  wall s := (Y.grid s).wall ∅
  mul s t := Y.mul s t ∅ ∅

/-- Padded data on the empty face (including marker). -/
def base : Padded T C where
  toTensorWalls := Y.empty
  mark s := (Y.grid s).mark ∅

@[simp] theorem toTensorWalls_base : Y.base.toTensorWalls = Y.empty := rfl

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
