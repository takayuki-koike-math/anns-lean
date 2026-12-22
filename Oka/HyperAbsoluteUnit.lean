module

public import Oka.HyperExactEvaluation

/-! The bounded-below derived unit remains a right derived unit after arbitrary postcomposition, by testing on complexes of injectives. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w' v'' u''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {E : Type u''} [Category.{v''} E]
open DerivedCategory
variable (G : Plus D ⥤ E)

def postUnit : (F.mapCochainComplexPlus ⋙ Plus.Q) ⋙ G ⟶
    Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ G :=
  Functor.whiskerRight F.rightDerivedFunctorPlusUnit G

omit [HasDerivedCategory C] [EnoughInjectives C] in
theorem derives_post : (CochainComplex.Plus.localizerMorphism C).Derives
    ((F.mapCochainComplexPlus ⋙ Plus.Q) ⋙ G) := by
  intro K L f v
  have : IsIso ((F.mapCochainComplexPlus ⋙ Plus.Q).map
      ((CochainComplex.Plus.localizerMorphism C).functor.map f)) :=
    CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F f v
  exact G.map_isIso _

theorem derived_post :
    (F.rightDerivedFunctorPlus ⋙ G).IsRightDerivedFunctor (postUnit F G)
      (CochainComplex.Plus.quasiIso C) := by
  apply (derives_post F G).isRightDerivedFunctor_of_isIso
  intro I
  change IsIso (G.map (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))
  infer_instance

def postDesc (H : Plus C ⥤ E) (b : (F.mapCochainComplexPlus ⋙ Plus.Q) ⋙ G ⟶ Plus.Q ⋙ H) :
    F.rightDerivedFunctorPlus ⋙ G ⟶ H :=
  let _ := derived_post F G
  (F.rightDerivedFunctorPlus ⋙ G).rightDerivedDesc (postUnit F G) (CochainComplex.Plus.quasiIso C) H b

@[reassoc]
theorem postDesc_app (H : Plus C ⥤ E)
    (b : (F.mapCochainComplexPlus ⋙ Plus.Q) ⋙ G ⟶ Plus.Q ⋙ H) (K : CochainComplex.Plus C) :
    G.map (F.rightDerivedFunctorPlusUnit.app K) ≫ (postDesc F G H b).app (Plus.Q.obj K) = b.app K :=
  let _ := derived_post F G
  (F.rightDerivedFunctorPlus ⋙ G).rightDerived_fac_app
    (postUnit F G) (CochainComplex.Plus.quasiIso C) H b K
end Oka.Grauert.Hyper.Exchange
