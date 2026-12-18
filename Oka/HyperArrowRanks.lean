module

public import Oka.HyperArrowFlat

/-! On each analytic fibre the dimension of the cone is the sum of the cokernel dimension in one degree and the kernel dimension in the next. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 105000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
open RegularSequence Hyper.Numeric
variable (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (a₂ : ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (t' : ProperTerms f L.obj)

def fibreConeIso (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) :
    fibreComplex f (arrowCone φ) y ≅
      arrowCone ((pull (pullback.fst f (pointIn y))).mapCochainComplexPlus.map φ) :=
  coneMapIso (pull (pullback.fst f (pointIn y))) φ

include p l q c

theorem cone_ranks (y : Y) (n : ℤ) :
    fibreSize f L y n + fibreSize f K y (n+1) =
    fibreSize f (arrowCone φ) y n + hyperRank f φ y n + hyperRank f φ y (n+1) :=
  let _ := Hyper.restrict_exact (fibreSpace f y).scalars
  cone_balance (ev (fibreSpace f y).R ⊤)
    (ModuleCat.restrictScalars.{0} (fibreSpace f y).scalars) _ n (fibreConeIso f φ y)
    (fibre_finite_each q c y n)
    (fibre_finite_each (cone_proper p q φ) (cone_coherent l c φ) y n)
    (fibre_finite_each p l y (n+1))

theorem cone_size (y : Y) (n : ℤ) :
    fibreSize f (arrowCone φ) y n = hyperCorank f φ y n + hyperNullity f φ y (n+1) := by
  have i := cone_ranks p l q c φ y n
  have e := hyper_corank_rank q c φ y n
  have r := hyper_rank_nullity p l φ y (n+1)
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
