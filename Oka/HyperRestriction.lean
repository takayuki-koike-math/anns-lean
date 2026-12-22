module

public import Oka.HyperCategories

/-! Restriction of a triangulated functor between cohomologically defined subcategories, with the forgetful comparison. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable (P : ObjectProperty (DerivedCategory.Plus C)) (Q : ObjectProperty (DerivedCategory.Plus D))
variable (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) (h : ∀ K, P K → Q (G.obj K))

def restrictFunctor : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ G) (fun K => h K.obj K.property)

def restrictionIso : restrictFunctor P Q G h ⋙ Q.ι ≅ P.ι ⋙ G :=
  Q.liftCompιIso _ _

variable [P.IsTriangulated] [Q.IsTriangulated] [G.CommShift ℤ]

instance restriction_shift : (restrictFunctor P Q G h).CommShift ℤ := by
  unfold restrictFunctor
  infer_instance

instance restriction_compare : NatTrans.CommShift (restrictionIso P Q G h).hom ℤ := by
  apply ObjectProperty.commShift_liftCompιIso_hom

instance restriction_tri [G.IsTriangulated] : (restrictFunctor P Q G h).IsTriangulated := by
  unfold restrictFunctor
  infer_instance
end Oka.Grauert.Hyper
