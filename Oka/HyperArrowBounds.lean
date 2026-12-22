module

public import Oka.HyperArrowInequality
public import Oka.HyperArrowOpen

/-! Unconditional upper semicontinuity for the sum of the source dimension and the corank, with analytic upper level sets and a dual expression by nullity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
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
variable (b₁ : ∀ y i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (b₂ : ∀ y i, FlatAlong f.lift (L.obj.X i) y X.scalars)
open CurveSelection

include p l q c

theorem kernel_cokernel_identity (y : Y) (n : ℤ) :
    fibreSize f K y n + hyperCorank f φ y n = fibreSize f L y n + hyperNullity f φ y n := by
  have h := hyper_corank_rank q c φ y n
  have k := hyper_rank_nullity p l φ y n
  omega

include a₁ a₂ in
theorem corank_bound_near (n : ℤ) :
    ∀ᶠ z in 𝓝 y, fibreSize f K z n + hyperCorank f φ z n ≤
      fibreSize f K y n + hyperCorank f φ y n := by
  filter_upwards [hyper_rank_inequality p l q c φ a₁ a₂ n] with z e
  have k := hyper_corank_rank q c φ y n
  have r := hyper_corank_rank q c φ z n
  omega

include a₁ a₂ in
theorem nullity_bound_near (n : ℤ) :
    ∀ᶠ z in 𝓝 y, fibreSize f L z n + hyperNullity f φ z n ≤
      fibreSize f L y n + hyperNullity f φ y n := by
  simp_rw [← kernel_cokernel_identity p l q c]
  exact corank_bound_near p l q c φ a₁ a₂ n

include b₁ b₂

theorem corank_sum_jump (n : ℤ) (d : ℕ) :
    AnalyticSubset Y.A {y | d ≤ fibreSize f K y n + hyperCorank f φ y n} := by
  have h := (stratified_degree p l n).combine (hyper_corank_degree p l q c φ n) (· + ·)
  apply near_increasing h (d ≤ ·)
  exact fun z => (corank_bound_near p l q c φ (b₁ z) (b₂ z) n).mono fun _ e b => b.trans e
end Oka.Grauert.AnalyticSpace.Cohomology
