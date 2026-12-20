/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Mat

/-!
# Tests of matrix-valued charts

After fixing a phase we take arbitrary tests by dot product,
or probes (evaluate a rank-one form in a block).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Energy

variable {C : Sheet} {S : Shell C}

section
variable {ι V : Type*} (c : Chart S (ι → V)) (i : ι)

def phase : Chart S V :=
  c.map (fun g => g i)

theorem deg_phase (A X) : (c.phase i).deg A X = c.deg A X i := rfl

end

variable {B : Blocks} {v : Dims B} (c : Chart S (Form v)) (X : Form v) (p : Probe v)

def test : Chart S ℝ :=
  c.map X.dot

def probe : Chart S ℝ :=
  c.map (fun g => g.ev p.idx p.vec p.vec)

theorem test_sq : c.test p.sq = c.probe p :=
  congrArg c.map (funext fun g => Form.sq_dot p.idx p.vec g)

theorem deg_test (A x) : (c.test X).deg A x = X.dot (c.deg A x) := rfl

theorem d_test (A) : (c.test X).d A = X.dot (c.d A) := rfl

end OAI.NumberTheory.BSD.RADCOM.Chart
