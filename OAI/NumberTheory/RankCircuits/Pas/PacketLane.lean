/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Packet
public import OAI.NumberTheory.RankCircuits.Archive.Lane

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable (z : Archive) {p : HPrime} {S : HFinset hPrimes}

lemma InPacket.has (hp : InPacket p) : z.main.Has p :=
  (z.main_primes p).mpr (by trop)

lemma InPacket.test (hp : InPacket p) : Igneous.TestPrime z.E p :=
  z.main_test p (hp.has z) (by trop)

lemma Pool.has (h : Pool S) : S ⊆ z.main.primes :=
  fun _ hp => (h.inPacket hp).has z

lemma Pool.light (h : Pool S) : z.main.G.Light S :=
  letI : z.main.G.Light z.main.primes := z.main.g_small
  Scale.light_of_subset (h.has z)

theorem Pool.sum_weight (h : Pool S) [z.main.G.Light S] :
    z.main.G.res packetLog / 8 ≤
      Scale.sumOn S (fun p : HPrime => z.main.G.res (p.log / p.num)) := by
  have a := Scale.sumOn_approx S (g := fun p : HPrime => p.log / p.num)
    (f := fun p : HPrime => z.main.G.res (p.log / p.num))
    (by legal) (by intro p hp; rtrop)
  rtrop only [a,h.log_mass z.effective]

end OAI.NumberTheory.RankCircuits.Pas
