module

public import Oka.HyperArrowIndex

/-! The loss of rank of a cohomology map under a move away from the centre is bounded by the sum of the dimension losses of source and target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 116000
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

theorem joint_lower (K L : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    ∃ r ≤ n, K.obj.IsStrictlyGE r ∧ L.obj.IsStrictlyGE r := by
  obtain ⟨d,h⟩ := K.property
  obtain ⟨b,u⟩ := L.property
  refine ⟨min (min d b) n,min_le_right _ _,?_,?_⟩
  · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun i e =>
      K.obj.isZero_of_isStrictlyGE d i (by omega)
  · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun i e =>
      L.obj.isZero_of_isStrictlyGE b i (by omega)

include p l q c a₁ a₂

theorem hyper_rank_inequality (n : ℤ) :
    ∀ᶠ z in 𝓝 y, hyperRank f φ y n + fibreSize f K z n + fibreSize f L z n ≤
      hyperRank f φ z n + fibreSize f K y n + fibreSize f L y n := by
  obtain ⟨r,h,u,v⟩ := joint_lower K L n
  have w : IntervalTerms f K r (n+1) := fun i _ => ⟨p i,l i⟩
  have d : IntervalTerms f L r (n+1) := fun i _ => ⟨q i,c i⟩
  filter_upwards [rank_difference_near p l q c φ a₁ a₂ r n,
    hyper_partial_near w (y := y) (fun i _ => a₁ i),
    hyper_partial_near d (y := y) (fun i _ => a₂ i)] with z e a b
  have i := a (n-1) (by omega)
  have j := b n (by omega)
  have k (x : Y) := partial_pair (f := f) (K := K) h x
  have t (x : Y) := partial_pair (f := f) (K := L) h x
  have k₁ := k y
  have k₂ := k z
  have t₁ := t y
  have t₂ := t z
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
