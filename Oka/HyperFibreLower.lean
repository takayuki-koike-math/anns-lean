module

public import Oka.HyperSemicontinuity
public import Oka.HyperLowerBound

/-! Vanishing below the term bound for the original direct image, ordinary fibre restrictions and their hypercohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 106000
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

theorem original_below (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (d₀ : ℤ) [K.obj.IsStrictlyGE d₀] {n : ℤ} (h : n < d₀) : IsZero (originalGroup f K n) := by
  have : (Plus.Q.obj K).IsGE d₀ :=
    (Plus.isGE_ι_obj_iff _ _).mp (inferInstanceAs ((Q.obj K.obj).IsGE d₀))
  exact Hyper.below (Transfer.direct f.lift.σ) (Plus.Q.obj K) d₀ n h

theorem fibre_below (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (d₀ : ℤ) [K.obj.IsStrictlyGE d₀] (y : Y) {n : ℤ} (h : n < d₀) :
    IsZero (fibreGroup f K y n) := by
  let _ := changed_ge (pullback.fst f (pointIn y)) K d₀
  let g := pullback.snd f (pointIn y)
  have v := original_below g (fibreComplex f K y) d₀ h
  exact ((vectorStalk star).map_isZero v).of_iso (pointGroup g (fibreComplex f K y) n)

include p l in
theorem fibre_size_below (y : Y) (h : n < d₀) : fibreSize f K y n = 0 :=
  (fibre_size_zero p l y n).mpr (fibre_below f K d₀ y h)
end Oka.Grauert.AnalyticSpace.Cohomology
