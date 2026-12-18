module

public import Oka.HyperPartialConstancy
public import Oka.HyperFibreCharacteristic

/-! Euler characteristic of the actual fibre hypercohomology and its evaluation term by term, with a finite sum on every fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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
variable (s : IsPullback j g f k)
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open CurveSelection
variable (b' : ∀ z i, FlatAlong f.lift (K.obj.X i) z X.scalars)
open Hyper.Numeric
open AnalyticSpace.Cohomology.Double

def fibreChi (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) :=
  weightSum sign (fun i => (fibreSize f K y i : ℤ))

theorem fibreChi_eq (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (y : Y) :
    fibreChi f K y = eulerChar (Plus.Q.obj (fibreComplex f K y)) (fibreSpace f y).scalars :=
  rfl

include t

theorem fibreTerms_finite (y : Y) : ∃ F : Finset ℤ, ∀ i ∉ F, IsZero ((fibreComplex f K y).obj.X i) := by
  have v := changed_terms t (FibreProduct.canonical f (pointIn y))
  have e := v.locally_finite.finite_nonempty_inter_compact (isCompact_univ (X := pt))
  refine ⟨e.toFinset,fun i h => Leray.zero_support.mpr ?_⟩
  apply Set.eq_empty_of_forall_notMem
  intro x a
  exact h (e.mem_toFinset.mpr ⟨_,⟨x,a,rfl⟩,Set.mem_univ _⟩)

theorem fibreTerm_compact (y : Y) (i : ℤ) :
    CompactCoherent ((fibreComplex f K y).obj.X i) := by
  have v := changed_terms t (FibreProduct.canonical f (pointIn y))
  refine ⟨v.coherent i,?_⟩
  simpa only [Set.preimage_univ,Set.inter_univ] using
    (v.proper i).compact (isCompact_univ (X := pt))

theorem fibreChi_terms (y : Y) :
    fibreChi f K y =
      weightSum sign (fun i => chi (fibreSpace f y) (restriction f (K.obj.X i) y)) := by
  obtain ⟨F,h⟩ := fibreTerms_finite t y
  simp only [fibreChi_eq,chi_eq]
  exact Hyper.terms_euler (IsComplexSpace.of_space _) (fibreComplex f K y) h
    (fibreTerm_compact t y)

theorem fibreChi_stratified : Stratified Y (fibreChi f K) :=
  (fibre_stratified t).map (fun w => weightSum sign (fun i => (w i : ℤ)))
end Oka.Grauert.AnalyticSpace.Cohomology
