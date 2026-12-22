module

public import Oka.HyperCurveBound
public import Oka.HyperFibreIsomorphism
public import Oka.CurveSelectUpper

/-! Pullback to a pointed disc and transport of the true fibre dimensions at all its points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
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

theorem disc_locally_compact : LocallyCompactSpace ball :=
  (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal.locallyCompactSpace

attribute [local instance] disc_locally_compact

include p s in
theorem changed_proper : ∀ i, ProperSupport g.base ((changed j K).obj.X i) :=
  fun i => proper_module s (p i)

include l in
theorem changed_coherent (j : W ⟶ X) : ∀ i, Coherent W.R ((changed j K).obj.X i) :=
  fun i => coherent_pull _ (l i)

include l s in
theorem changed_flat (z : Z) (a : ∀ i, FlatAlong f.lift (K.obj.X i) (k.base z) X.scalars) :
    ∀ i, FlatAlong g.lift ((changed j K).obj.X i) z W.scalars :=
  fun i => flat_module s (l i) z (a i)

include p l in
theorem disc_frequent {g : W ⟶ disc} {k : disc ⟶ Y} (s : IsPullback j g f k)
    (z : disc) (a : ∀ i, FlatAlong f.lift (K.obj.X i) (k.base z) X.scalars) (n : ℤ) :
    ∃ᶠ w in 𝓝[≠] z, fibreSize f K (k.base w) n ≤ fibreSize f K (k.base z) n := by
  have h := curve_frequent unitChart (f := g) (y := z) (changed j K)
    (changed_proper p s) (changed_coherent l j) (changed_flat l s z a) (punctured z) n
  exact h.mono fun w t => (fibre_size_pull s w p l n).symm.le.trans
    (t.trans (fibre_size_pull s z p l n).le)

include p l a in
theorem disc_test (n : ℤ) :
    discTest (fun z => fibreSize f K z n) (· ≤ ·) y := by
  intro γ e
  subst y
  exact disc_frequent p l (FibreProduct.canonical f γ) CurveSelection.center a n
end Oka.Grauert.AnalyticSpace.Cohomology
