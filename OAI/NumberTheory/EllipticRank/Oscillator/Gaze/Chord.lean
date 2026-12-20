/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Cast
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Pitch
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Wind

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable (E : EC.Env) {A : Arena topS} {V : A.Obj}
abbrev Tone := HZMod (masterN E)

@[internal] def note (j : Marker) : Packet E ⟶ᵢ Tone E :=
  opack fun p => marks p j

theorem tone_log : hlog (masterN E) ≤ Q 600 := by rw [master_cast]; trop

theorem tone_info : info (Tone E) ≤ Q 600 := by
  rw [Tone,info_zmod]; exact tone_log E

theorem note_uniform (j : Marker) : hUniform (note E j) := by
  standardize; exact Uniform.fst.comp (uniform_coordinate j)

variable {E}

open Drift

/-- Word version, with clock smoothing through time t. -/
@[internal] def bow (x : Packet E ⟶ᵢ Tone E) (t : ℕˢ) (z : ℝˢ) : Keys E :=
  opack fun i => salt x (markSD (z + packet t i * mesh))

theorem bow_val (x : Packet E ⟶ᵢ Tone E) (t z i) :
    bow x t z i = salt x (markSD (z + packet t i * mesh)) := by standardize; rfl

theorem bow_end (x : Packet E ⟶ᵢ Tone E) (z i) :
    bow x endTime z i = salt x (markSD (z+stamp i)) := by rw [bow_val,packet_final]

namespace Console

variable (c : Console E V)

/-- Unsmoothed channel curve (sampler at every parameter). -/
def stringAt (x : Packet E ⟶ᵢ Tone E) (z : ℝˢ) :=
  c.leaf (salt x (markSD z))

variable [Oven V]

@[legal] theorem legal_stringAt : Legal c.stringAt := by unfold stringAt; legal

omit [Oven V] in
theorem wind_bow (x : Packet E ⟶ᵢ Tone E) (t z) :
    wind (c.stringAt x) t z = c.rise (bow x t z) := by
  simp only [wind,stringAt,rise,word,bow_val]
