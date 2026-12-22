module

public import Oka.HyperDiscBound

/-! Upper semicontinuity at a single flat fibre, and analytic jumping loci on arbitrary, possibly nonreduced complex bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 96000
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

include p l

include a in
theorem fibre_near_le (n : ℤ) :
    ∀ᶠ z in 𝓝 y, fibreSize f K z n ≤ fibreSize f K y n :=
  (near_le_iff_disc (stratified_degree p l n)).mpr (disc_test p l a n)

include a in
theorem fibre_upper_at (n : ℤ) :
    UpperSemicontinuousAt (fun z => fibreSize f K z n) y :=
  disc_upper_at (stratified_degree p l n) (disc_test p l a n)

include a in
theorem fibre_zero_near (n : ℤ) (h : IsZero (fibreGroup f K y n)) :
    ∀ᶠ z in 𝓝 y, IsZero (fibreGroup f K z n) := by
  filter_upwards [fibre_near_le p l a n] with z e
  exact (fibre_size_zero p l _ _).mp (Nat.eq_zero_of_le_zero (e.trans_eq
    ((fibre_size_zero p l _ _).mpr h)))

include b'

theorem fibre_upper (n : ℤ) :
    UpperSemicontinuous (fun z => fibreSize f K z n) :=
  fun z => fibre_upper_at p l (b' z) n

theorem fibre_jump (n : ℤ) (r : ℕ) :
    AnalyticSubset Y.A {z | r ≤ fibreSize f K z n} :=
  level_analytic (stratified_degree p l n) (fun z => disc_test p l (b' z) n) r

theorem fibre_nonzero (n : ℤ) :
    AnalyticSubset Y.A {z | ¬ IsZero (fibreGroup f K z n)} := by
  simpa only [Nat.one_le_iff_ne_zero,ne_eq,fibre_size_zero p l] using
    fibre_jump p l b' n 1
end Oka.Grauert.AnalyticSpace.Cohomology
