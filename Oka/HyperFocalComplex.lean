module

public import Oka.HyperFocalHomology
public import Oka.HyperDerivedEdge

/-! Cohomology in an isolated degree agrees with evaluation. This identification transports strictly along maps of complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
open DerivedCategory
variable {K L : CochainComplex.Plus C} {n : ℤ}
variable (k : Isolated (K.obj.sc n)) (l : Isolated (L.obj.sc n))

def term : (Plus.homologyFunctor C n).obj (Plus.Q.obj K) ≅ K.obj.X n :=
  (factorH C n).app K ≪≫ focus k

@[reassoc]
theorem term_natural (u : K ⟶ L) :
    (Plus.homologyFunctor C n).map (Plus.Q.map u) ≫ (term l).hom =
      (term k).hom ≫ u.hom.f n := by
  have a : (Plus.homologyFunctor C n).map (Plus.Q.map u) ≫ (factorH C n).hom.app L =
      (factorH C n).hom.app K ≫ HomologicalComplex.homologyMap u.hom n :=
    (factorH C n).hom.naturality u
  have b : HomologicalComplex.homologyMap u.hom n ≫ (focus l).hom =
      (focus k).hom ≫ u.hom.f n :=
    focus_natural k l ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map u.hom)
  change _ ≫ (factorH C n).hom.app L ≫ (focus l).hom =
    ((factorH C n).hom.app K ≫ (focus k).hom) ≫ u.hom.f n
  erw [← assoc,a,assoc,b]
  exact (assoc _ _ _).symm

omit [HasDerivedCategory C] [HasDerivedCategory D] in
theorem isolated_map (k : Isolated (K.obj.sc n)) :
    Isolated ((F.mapCochainComplexPlus.obj K).obj.sc n) := k.map F
end Oka.Grauert.Hyper.Exchange
