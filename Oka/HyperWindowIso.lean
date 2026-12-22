module

public import Oka.HyperWindowTransport
public import Oka.HyperIntervalFunctor

/-! Transport of windows along additive functors and along isomorphisms of bounded below complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable (K : CochainComplex.Plus C)
variable {a b c d : EInt} {i j : ℤ}

def mapWindow (a b : EInt) :
    F.mapCochainComplexPlus.obj (window K a b) ≅ window (F.mapCochainComplexPlus.obj K) a b :=
  (CochainComplex.Plus.ι D).preimageIso
    (Hom.isoOfComponents (C₁ := (F.mapHomologicalComplex (.up ℤ)).obj (interval K.obj a b))
      (C₂ := interval (mapped F K.obj) a b) (componentMap F K.obj a b)
      (fun i j _ => component_diff F K.obj a b i j))

variable {K} {L : CochainComplex.Plus C} (u : K ≅ L)

theorem iso_band (a b : EInt) :
    IsIso (bandMap u.hom.hom a b) := by
  have h : ∀ i, IsIso ((bandMap u.hom.hom a b).f i) := by
    intro i
    by_cases v : active a b i
    · let s := ((CochainComplex.Plus.ι C) ⋙ eval C (.up ℤ) i).mapIso u
      exact (termIso K.obj v ≪≫ s ≪≫ (termIso L.obj v).symm).isIso_hom
    · exact (off_zero K.obj v).isIso (off_zero L.obj v) _
  exact Hom.isIso_of_components _

def windowIso (a b : EInt) : window K a b ≅ window L a b :=
  let _ := iso_band u a b
  let s := asIso (bandMap u.hom.hom a b)
  (CochainComplex.Plus.ι C).preimageIso s
end Oka.Grauert.Hyper.Terms
