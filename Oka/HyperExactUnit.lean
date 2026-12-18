module

public import Oka.HyperCompositeCriterion
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! For an exact functor the derivation unit is invertible on all bounded-below complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable [F.PreservesHomology]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem exact_computes : Computes F (fun _ => True) := by
  have t : Adapted (fun _ : C => True) :=
    ⟨fun _ _ => trivial,fun _ => trivial,fun _ _ => trivial,fun _ _ _ => trivial⟩
  let _ := Functor.preservesFiniteLimits_of_preservesHomology F
  let _ := Functor.preservesFiniteColimits_of_preservesHomology F
  exact t.computes F (fun _ e _ => e.map_of_exact F)

theorem exact_unit : IsIso F.rightDerivedFunctorPlusUnit :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
    (exact_computes F).unit F K (fun _ => trivial)

def exactUnitIso :
    F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus :=
  let _ := exact_unit F
  asIso F.rightDerivedFunctorPlusUnit

def homologyExact (n : ℤ) :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D ⋙ homologyFunctor D (.up ℤ) n ≅
      CochainComplex.Plus.ι C ⋙ homologyFunctor C (.up ℤ) n ⋙ F :=
  Functor.isoWhiskerLeft (CochainComplex.Plus.ι C ⋙ shortComplexFunctor C (.up ℤ) n)
    (ShortComplex.homologyFunctorIso F)
end Oka.Grauert.Hyper
