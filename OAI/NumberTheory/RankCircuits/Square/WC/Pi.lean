/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec
public import OAI.NumberTheory.RankCircuits.HX.Hyper

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve

/-- Small products. -/
class HasPi {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} (W : Curve C H t) where
  pi' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i)) :
    Legal A → Legal A' → Legal α → W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p)
  legal_pi' : Legal @pi'
  arrow_eval' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (pi' α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i)
  arrow_single' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (α i).Arrow (pi' α hA hA' hα) (Hom.single A i) (fun p => Hom.single (fun j => A' j p) i)

end Curve

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable [W.HasPi] {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

variable (α)

def pi (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p) :=
  HasPi.pi' α hA hA' hα

@[legal] theorem legal_pi : Legal (@pi G _ C _ H t W _) :=
  HasPi.legal_pi'

theorem arrow_eval (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i) :=
  HasPi.arrow_eval' α hA hA' hα i

theorem arrow_single (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
      (fun p => Hom.single (fun j => A' j p) i) :=
  HasPi.arrow_single' α hA hA' hα i

variable [W.Sound]

variable (β)

variable (I)

/-- Constant bundle product. -/
def copow (a : W.Bundle X X') :
    W.Bundle (Πₕ _ : I, X) (fun p => Πₕ _ : I, X' p) := by
  have : Legal X' := a.legal_hot
  exact pi (fun _ => a)

variable {I}

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
