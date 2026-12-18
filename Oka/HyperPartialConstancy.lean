module

public import Oka.HyperPartialJump

/-! A jump in one degree splits into two nonnegative partial jumps. A gap freezes each of the adjacent alternating sums. -/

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
variable {r u : ℤ} [K.obj.IsStrictlyGE r]
variable (w : IntervalTerms f K r u) (v : IntervalFlat f K r u y)
variable (q : ∀ z, IntervalFlat f K r u z)

omit [K.obj.IsStrictlyGE r] in
theorem partial_pair (h : r ≤ n) (z : Y) :
    fibrePartial f K r (n-1) z + fibrePartial f K r n z = fibreSize f K z n :=
  partial_sum _ h

include w v

theorem constant_pair (b : r ≤ n) (h : n < u) :
    ∀ᶠ z in 𝓝 y, fibreSize f K z n = fibreSize f K y n ↔
      fibrePartial f K r (n-1) z = fibrePartial f K r (n-1) y ∧
      fibrePartial f K r n z = fibrePartial f K r n y := by
  filter_upwards [hyper_partial_near w v] with z g
  have t := g n h
  have a := g (n-1) (by omega)
  have e := partial_pair (f := f) (K := K) b z
  have d := partial_pair (f := f) (K := K) b y
  omega

theorem constant_partial_iff (b : r ≤ n) (h : n < u) :
    (∀ᶠ z in 𝓝 y, fibreSize f K z n = fibreSize f K y n) ↔
      (∀ᶠ z in 𝓝 y, fibrePartial f K r (n-1) z = fibrePartial f K r (n-1) y) ∧
      (∀ᶠ z in 𝓝 y, fibrePartial f K r n z = fibrePartial f K r n y) := by
  rw [← eventually_and]
  exact eventually_congr (constant_pair w v b h)

theorem gap_constant (b : r ≤ n) (h : n < u) (g : IsZero (fibreGroup f K y n)) :
    ∀ᶠ z in 𝓝 y, fibrePartial f K r (n-1) z = fibrePartial f K r (n-1) y ∧
      fibrePartial f K r n z = fibrePartial f K r n y := by
  have z : fibreSize f K y n = 0 := by
    let _ := interval_finite w h y
    rw [fibreSize,Module.finrank_zero_iff]
    exact ModuleCat.isZero_iff_subsingleton.mp g
  filter_upwards [constant_pair w v b h,interval_near w v] with t e a
  exact e.mp (le_antisymm (a n h) (z.le.trans (Nat.zero_le _)))
end Oka.Grauert.AnalyticSpace.Cohomology
