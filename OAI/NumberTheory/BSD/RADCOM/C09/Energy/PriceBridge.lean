/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.PriceDefs
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments

/-!
# Using packet energy with a kernel price
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} (k : KernelPrice G) [k.Basic]

lemma PacketBound.regular_profile {a} (h : PacketBound a k.cost)
    (hg : G.Full) (p : Packet) : k.Regular (p.profile G) := by
  obtain ⟨_,_,he⟩ := h
  exact KernelPrice.Basic.regular (p.lsc_profile G)
    (by rw [p.mass_profile hg]; exact lt_add_of_pos_left _ zero_lt_one)
    (he p zero_lt_one).2.1

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
