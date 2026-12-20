/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Flux.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X Y Z W : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I] {A B : I → m.C.Obj}

namespace Clean

variable {f : X ⟶ₕ Y}

theorem pair {g : X ⟶ₕ Z} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) (hz : Bare Z) :
    Clean (f.pair g) := by
  let a := Spell.fst X (Y ×ₕ Z)
  let b := Spell.snd X (Y ×ₕ Z)
  have x := hx.prod (hy.prod hz)
  have h := hf.washed_graph.viaPre (a.pair ((Spell.fst Y Z).comp b)) x
  have k := hg.washed_graph.viaPre (a.pair ((Spell.snd Y Z).comp b)) x
  change Washed (f.pair g).graph
  convert h.inf k using 1
  ext; simp [HX.Obj.El.ext_iff]

theorem comp {g : Y ⟶ₕ Z} (hg : Clean g) (hf : Clean f)
    (hx : Bare X) (hz : Bare Z) : Clean (g.comp f) := by
  have hy : Bare Y := ⟨hg.zero_num,hf.zero_den⟩
  let p := Spell.fst X (Y ×ₕ Z)
  let q := Spell.snd X (Y ×ₕ Z)
  let r := (Spell.fst Y Z).comp q
  let s := (Spell.snd Y Z).comp q
  have x := hx.prod (hy.prod hz)
  have t := ((hf.washed_graph.viaPre (p.pair r) x).inf
    (hg.washed_graph.viaPre q x)).viaImage (p.pair s) (hx.prod hz)
  change Washed (g.comp f).graph
  convert t using 1
  ext
  simp [hx_mem,HX.Obj.El.exists_pair,HX.Obj.El.ext_iff,and_assoc]

theorem pi {g : ∀ i, X ⟶ₕ A i} (h : ∀ i, Clean (g i))
    (hx : Bare X) (ha : ∀ i, Bare (A i))
    (hA : Legal A := by legal) (hg : Legal g := by legal) :
    Clean (Hom.pi g) := by
  let p := Spell.fst X (Πₕ i, A i)
  let q := Spell.snd X (Πₕ i, A i)
  have k := (Washed.pi fun i => (h i).washed_graph).viaPre
    (Spell.pi (fun i => p.pair ((Spell.eval A i).comp q)))
    (hx.prod (Bare.pi ha))
  change Washed (Hom.pi g).graph
  convert k using 1
  ext
  simp (disch := licit) [hx_mem,HX.Obj.El.pi_ext_iff]

theorem block {g : ∀ i, A i ⟶ₕ B i} (h : ∀ i, Clean (g i))
    (ha : ∀ i, Bare (A i)) (hb : ∀ i, Bare (B i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hg : Legal g := by legal) :
    Clean (Hom.block g) :=
  have x := Bare.pi ha
  pi (fun i => (h i).comp (.spell (.eval A i) x (ha i)) x (hb i)) x hb

theorem pow (hf : Clean f) (hx : Bare X) (hy : Bare Y) (I : NSA.Obj.{0}) [z.G.Small I] :
    Clean (f.pow I) :=
  block (fun _ => hf) (fun _ => hx) (fun _ => hy)

theorem add {g : X ⟶ₕ Y} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) :
    Clean (f+g) :=
  have hp : Clean (Hom.plus Y) :=
    spell (Spell.ofDesc ((Descends.fst Y Y).add (Descends.snd Y Y))) (hy.prod hy) hy
  hp.comp (hf.pair hg hx hy hy) hx hy
