module

public import Oka.HyperTriangleRank

/-! Rank balance with an isomorphic third complex. Additive functors preserve the cochain cone without an exactness assumption. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 131000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory Pretriangulated Numeric
variable (R : D ⥤ ModuleCat.{0} ℂ) [R.PreservesZeroMorphisms] [R.PreservesHomology]
variable (A : Triangle (Plus C)) (h : A ∈ distTriang _)
variable {K L : CochainComplex.Plus C} (φ : K ⟶ L)

def coneMapIso :
    F.mapCochainComplexPlus.obj (arrowCone φ) ≅ arrowCone (F.mapCochainComplexPlus.map φ) :=
  ObjectProperty.isoMk _ (CochainComplex.mappingCone.mapHomologicalComplexIso φ.hom F)

theorem cone_balance (n : ℤ) {M : CochainComplex.Plus C} (e : M ≅ arrowCone φ)
    (a : FiniteAt R ((derivedH F n).obj (Plus.Q.obj L)))
    (b : FiniteAt R ((derivedH F n).obj (Plus.Q.obj M)))
    (c : FiniteAt R ((derivedH F (n+1)).obj (Plus.Q.obj K))) :
    size R ((derivedH F n).obj (Plus.Q.obj L)) +
      size R ((derivedH F (n+1)).obj (Plus.Q.obj K)) =
    size R ((derivedH F n).obj (Plus.Q.obj M)) +
      rank R ((derivedH F n).map (Plus.Q.map φ)) +
      rank R ((derivedH F (n+1)).map (Plus.Q.map φ)) := by
  let i := (derivedH F n).mapIso (Plus.Q.mapIso e)
  rw [size_iso R i]
  exact triangle_rank F R _ (arrow_triangle_distinguished φ) n a
    ((stable R).of_iso i.symm b) c
end Oka.Grauert.Hyper.Exchange
