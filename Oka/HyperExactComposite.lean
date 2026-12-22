module

public import Oka.HyperExactEvaluation

/-! Derived functors and exact postcomposition, with no bounded cohomological dimension assumption. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
variable [G.PreservesHomology]

def postExact :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  computesIso F G (exact_computes G) (fun _ _ => trivial)

instance postExact_shift : (postExact F G).hom.CommShift ℤ :=
  inferInstanceAs ((comparison F G).CommShift ℤ)

def postExactH (n : ℤ) :
    derivedH (F ⋙ G) n ≅ derivedH F n ⋙ G :=
  Functor.isoWhiskerRight (postExact F G) (DerivedCategory.Plus.homologyFunctor E n) ≪≫
    Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (exactEvaluation G n)
end Oka.Grauert.Hyper
