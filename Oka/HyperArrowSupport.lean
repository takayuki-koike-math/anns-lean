module

public import Oka.HyperConeBalance
public import Oka.HyperFinitePrefix
public import Oka.HyperFibreMapNumbers
public import Oka.HyperLimitSupport
public import Oka.SupportBoundarySupport

/-! The precise support of each cone term and stability of coherence and properness on supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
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

theorem cone_term_support (i : ℤ) : moduleSupport ((arrowCone φ).obj.X i) =
    moduleSupport (K.obj.X (i+1)) ∪ moduleSupport (L.obj.X i) := by
  rw [Locality.support_iso (arrowConeTerm φ i)]
  exact support_shortExact_eq _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

include p q in
theorem cone_proper (i : ℤ) : ProperSupport f.base ((arrowCone φ).obj.X i) := by
  unfold ProperSupport
  rw [cone_term_support]
  exact SupportTrace.proper_union (p (i+1)) (q i)

include l c in
theorem cone_coherent (i : ℤ) : Coherent X.R ((arrowCone φ).obj.X i) := by
  have w := (IsComplexSpace.of_space X).stable_coherent
  apply w.of_iso (arrowConeTerm φ i)
  exact w.extension _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
    (l (i+1)) (c i)
end Oka.Grauert.AnalyticSpace.Cohomology
