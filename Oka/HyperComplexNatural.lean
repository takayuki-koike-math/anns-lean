module

public import Oka.HyperModels

/-! Naturality of the comparison with termwise application on bounded-below complexes of injectives. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {K L : CochainComplex.Plus C} (u : K ⟶ L)
variable (a : ∀ i, Injective (K.obj.X i)) (b : ∀ i, Injective (L.obj.X i))

include a b in
theorem unit_inverse :
    let _ := injective_unit F K a
    let _ := injective_unit F L b
    F.rightDerivedFunctorPlus.map (Plus.Q.map u) ≫ inv (F.rightDerivedFunctorPlusUnit.app L) =
      inv (F.rightDerivedFunctorPlusUnit.app K) ≫ Plus.Q.map (F.mapCochainComplexPlus.map u) := by
  dsimp only
  let _ := injective_unit F K a
  let _ := injective_unit F L b
  have g := F.rightDerivedFunctorPlusUnit.naturality u
  simp only [Functor.comp_map] at g
  rw [← cancel_epi (F.rightDerivedFunctorPlusUnit.app K),← assoc,← g,
    assoc,IsIso.hom_inv_id,comp_id,IsIso.hom_inv_id_assoc]

theorem complexIso_natural (n : ℤ) :
    (derivedH F n).map (Plus.Q.map u) ≫ (complexIso F L b n).hom =
      (complexIso F K a n).hom ≫ homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n := by
  let _ := injective_unit F K a
  let _ := injective_unit F L b
  change (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map (Plus.Q.map u)) ≫
    ((Plus.homologyFunctor D n).map (inv (F.rightDerivedFunctorPlusUnit.app L)) ≫
      (homologyFunctorFactors D n).hom.app ((F.mapCochainComplexPlus.obj L).obj)) =
    ((Plus.homologyFunctor D n).map (inv (F.rightDerivedFunctorPlusUnit.app K)) ≫
      (homologyFunctorFactors D n).hom.app ((F.mapCochainComplexPlus.obj K).obj)) ≫ _
  erw [← assoc,← (Plus.homologyFunctor D n).map_comp,unit_inverse F u a b,
    (Plus.homologyFunctor D n).map_comp,assoc,assoc]
  apply congrArg (fun z => (Plus.homologyFunctor D n).map
    (inv (F.rightDerivedFunctorPlusUnit.app K)) ≫ z)
  exact (homologyFunctorFactors D n).hom.naturality
    ((F.mapHomologicalComplex (.up ℤ)).map u.hom)
end Oka.Grauert.Hyper
