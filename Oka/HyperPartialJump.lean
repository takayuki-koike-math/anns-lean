module

public import Oka.HyperIntervalJump
public import Oka.HyperPartialOrder

/-! Analytic upper level sets for signed partial Euler sums. Only terms through the following degree enter the assumptions. -/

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
variable {r u : ℤ} [K.obj.IsStrictlyGE r]
variable (w : IntervalTerms f K r u) (v : IntervalFlat f K r u y)
variable (q : ∀ z, IntervalFlat f K r u z)

/-- The sign of the last term is positive, even when the lower endpoint is negative. -/
def fibrePartial (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (r n : ℤ) (z : Y) : ℤ :=
  partialEuler r n (fibreSize f K z)

theorem hyper_partial_prefix (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (r : ℤ) (h : n < u) (z : Y) :
    fibrePartial f K r n z = fibrePartial f (prefixTo K u) r n z :=
  partial_congr fun i e => prefix_size f K z u i (e.2.trans_lt h)

include w

theorem hyper_partial_stratified (h : n < u) : Stratified Y (fibrePartial f K r n) := by
  rw [funext (hyper_partial_prefix f K r h)]
  exact (fibre_stratified w.proper).map (partialEuler r n)

include v in
theorem hyper_partial_near :
    ∀ᶠ z in 𝓝 y, ∀ n < u, fibrePartial f K r n z ≤ fibrePartial f K r n y := by
  let _ := prefix_ge K r u
  filter_upwards [near_morse w.proper v.prefix r] with z e n h
  rw [hyper_partial_prefix f K r h,hyper_partial_prefix f K r h y]
  exact e.strong n

include v in
theorem hyper_partial_upper_at (h : n < u) :
    UpperSemicontinuousAt (fibrePartial f K r n) y := by
  intro b d
  filter_upwards [hyper_partial_near w v] with z e using (e n h).trans_lt d

include q

theorem hyper_partial_upper (h : n < u) :
    UpperSemicontinuous (fibrePartial f K r n) :=
  fun z => hyper_partial_upper_at w (q z) h

theorem hyper_partial_jump (h : n < u) (b : ℤ) :
    AnalyticSubset Y.A {z | b ≤ fibrePartial f K r n z} :=
  ((hyper_partial_stratified w h).test (b ≤ ·)).closed
    (upperSemicontinuous_iff_isClosed_preimage.mp (hyper_partial_upper w q h) b)
end Oka.Grauert.AnalyticSpace.Cohomology
