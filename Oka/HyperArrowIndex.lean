module

public import Oka.HyperAdjacentRank
public import Oka.HyperArrowJump
public import Oka.HyperPartialConstancy

/-! A rank formula using three partial Euler sums, with pointwise assumptions only on the terms and no local finiteness hypothesis. -/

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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) (φ : K ⟶ L)
open RegularSequence Hyper.Numeric
variable (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (a₂ : ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (t' : ProperTerms f L.obj)
variable (b₁ : ∀ y i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (b₂ : ∀ y i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (r : ℤ) [K.obj.IsStrictlyGE r] [L.obj.IsStrictlyGE r]

theorem cone_ge : (arrowCone φ).obj.IsStrictlyGE (r-1) := by
  have e := CochainComplex.isStrictlyGE_mappingCone φ.hom r r (min (r-1) r)
  rw [min_eq_left (by omega)] at e
  exact e

include p l q c

theorem cone_partial (y : Y) (n : ℤ) :
    fibrePartial f (arrowCone φ) (r-1) (n-1) y + (hyperRank f φ y n : ℤ) =
      fibrePartial f K r n y + fibrePartial f L r (n-1) y := by
  refine adjacent_rank (fun _ h => fibre_size_below q c r y h) ?_
    (cone_ranks p l q c φ y) n
  intro i e
  have w := hyper_rank_nullity p l φ y i
  rw [fibre_size_below p l r y e] at w
  exact (Nat.add_eq_zero_iff.mp w).1

include a₁ a₂ in
theorem rank_difference_near (n : ℤ) :
    ∀ᶠ z in 𝓝 y, fibrePartial f K r n z + fibrePartial f L r (n-1) z - (hyperRank f φ z n : ℤ) ≤
      fibrePartial f K r n y + fibrePartial f L r (n-1) y - (hyperRank f φ y n : ℤ) := by
  let _ := cone_ge φ r
  have w : IntervalTerms f (arrowCone φ) (r-1) n := fun i _ =>
    ⟨cone_proper p q φ i,cone_coherent l c φ i⟩
  filter_upwards [hyper_partial_near w (y := y) (fun i _ => cone_flat φ a₁ a₂ i)] with z e
  rw [← cone_partial p l q c φ r z, ← cone_partial p l q c φ r y,
    add_sub_cancel_right, add_sub_cancel_right]
  exact e (n-1) (by omega)
end Oka.Grauert.AnalyticSpace.Cohomology
