/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Turn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable [h.B.Rolls] {q : Hot h.B}

variable [Sized h t]

variable [Steady h t]

theorem Screens.roll {U : Film h a} {u : (q.fire t).Zone a} (e : Screens U u)
    {X x} (k : t.Fix X x) :
    Screens (U.roll X) (u.roll x) :=
  turns e k

theorem Screens.rollPre {U V : Film h a} {u v : (q.fire t).Zone a}
    (e : Screens U u) (k : Screens V v) {X x} (d : t.Fix X x) :
    Screens (U ⊓ V.back X) (u.rollPre x v) :=
  e.inf (returns k d)
