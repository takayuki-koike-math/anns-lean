module

public import Oka.HyperExtension
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Evaluation of the actual bounded-below right derived functor using any bounded-below complex of injectives. -/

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

abbrev derivedH (n : ℤ) : DerivedCategory.Plus C ⥤ D :=
  F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n

theorem injective_unit (K : CochainComplex.Plus C)
    (h : ∀ n, Injective (K.obj.X n)) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex (InjectiveObject C) ℤ := liftObjectProperty _ K.obj h
  have a : CochainComplex.plus (InjectiveObject C) L := by
    obtain ⟨n,b⟩ := K.property
    exact ⟨n,(CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff L
      (InjectiveObject.ι C) n).mp b⟩
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj ⟨L,a⟩)))

def complexIso (K : CochainComplex.Plus C) (h : ∀ n, Injective (K.obj.X n)) (n : ℤ) :
    (derivedH F n).obj (DerivedCategory.Plus.Q.obj K) ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology n :=
  let _ := injective_unit F K h
  (DerivedCategory.Plus.homologyFunctor D n).mapIso
    (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm ≪≫
      (DerivedCategory.homologyFunctorFactors D n).app _

def compute (M : DerivedCategory.Plus C) (K : CochainComplex.Plus C)
    (h : ∀ n, Injective (K.obj.X n)) (e : M ≅ DerivedCategory.Plus.Q.obj K) (n : ℤ) :
    (derivedH F n).obj M ≅ ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology n :=
  (derivedH F n).mapIso e ≪≫ complexIso F K h n
end Oka.Grauert.Hyper
