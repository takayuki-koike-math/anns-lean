module

public import Oka.HyperDiscCriterion

/-! A two-degree criterion for local constancy of a single fibre dimension. The disc maps are not assumed to be transverse. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 109000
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
variable (d₀ : ℤ) [K.obj.IsStrictlyGE d₀]
attribute [local instance] disc_locally_compact disc_preconnected

include p l a

theorem size_const_iff_disc (n : ℤ) :
    (∀ᶠ z in 𝓝 y, fibreSize f K z n = fibreSize f K y n) ↔
      DiscComparison f K y (n-1) ∧ DiscComparison f K y n := by
  obtain ⟨r,hr⟩ := K.property
  rw [← partial_const_iff_disc p l a r,← partial_const_iff_disc p l a r]
  by_cases h : r ≤ n
  · have w : IntervalTerms f K r (n+1) := fun i _ => ⟨p i,l i⟩
    exact constant_partial_iff w (fun i _ => a i) h (by omega)
  · have u := lt_of_not_ge h
    have e (z : Y) : fibreSize f K z n = 0 := fibre_size_below p l r z u
    simp only [e,fibrePartial,partial_before _ u,partial_before _ (show n-1 < r by omega),
      eventually_true, and_self]

theorem size_const_iff_free_disc (n : ℤ) :
    (∀ᶠ z in 𝓝 y, fibreSize f K z n = fibreSize f K y n) ↔
      DiscFree f K y n ∧ DiscFree f K y (n+1) := by
  rw [size_const_iff_disc p l a,← disc_comparison_zero p l a,← disc_comparison_zero p l a,
    disc_bound_zero p l,disc_bound_zero p l,sub_add_cancel]
end Oka.Grauert.AnalyticSpace.Cohomology
