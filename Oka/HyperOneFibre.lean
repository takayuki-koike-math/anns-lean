module

public import Oka.HyperDegreeStrata
public import Oka.HyperCohomological
public import Oka.HyperFibreRange

/-! A single fibre detects vanishing of the full derived direct image over every nonempty base change of a connected adapted base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 119000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
variable (o : IsPullback a b f (i ≫ k)) (u : ∀ n, UniversalDegree f K k n)

abbrev derivedAfter (j : W ⟶ X) (g : W ⟶ Z) :=
  (pull j).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
    (Transfer.direct g.lift.σ).rightDerivedFunctorPlus

theorem derivedAfter_zero :
    IsZero ((derivedAfter j g).obj K) ↔ ∀ n, IsZero (pushGroup j g K n) :=
  Hyper.zero_iff _

theorem derivedAfter_map (φ : K ⟶ L) :
    IsIso ((derivedAfter j g).map φ) ↔ ∀ n, IsIso ((pushFunctor j g n).map φ) :=
  DerivedCategory.Plus.isIso_iff _

variable [PreconnectedSpace Z] [Nonempty D] (w : Z)

include p l u o

theorem derived_one_fibre :
    IsZero ((derivedAfter a b).obj K) ↔ ∀ n, IsZero (fibreGroup f K (k.base w) n) :=
  derivedAfter_zero.trans (forall_congr' fun n => UniversalDegree.one_fibre p l (u n) o w)

theorem size_one_fibre :
    IsZero ((derivedAfter a b).obj K) ↔ ∀ n, fibreSize f K (k.base w) n = 0 :=
  (derived_one_fibre p l o u w).trans (forall_congr' fun n => (fibre_size_zero p l _ n).symm)
end Oka.Grauert.AnalyticSpace.Cohomology
