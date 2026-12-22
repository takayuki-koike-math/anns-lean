module

public import Oka.HyperSemicontinuity
public import Oka.HyperFibreDegrees
public import Oka.CurveSelectSimultaneous

/-! Simultaneous specialization inequalities on a neighbourhood and analytic loci for monotone tests on cohomology profiles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 99500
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

include p l a in
theorem fibre_near_below (m : ℤ) :
    ∀ᶠ z in 𝓝 y, ∀ n < m, fibreSize f K z n ≤ fibreSize f K y n := by
  have t := common_near (p := y) (stratified_below p l m)
    (fun n w => w n ≤ fibreSize f K y n.val)
    (fun n => fibre_near_le p l a n.val)
  exact t.mono fun _ h n e => h ⟨n,e⟩

include p l b' in
theorem profile_jump_below (m : ℤ) (P : (Set.Iio m → ℕ) → Prop)
    (h : ∀ u v, u ≤ v → P u → P v) :
    AnalyticSubset Y.A {z | P (fun n => fibreSize f K z n.val)} := by
  apply near_increasing (stratified_below p l m) P
  intro x
  filter_upwards [fibre_near_below p l (b' x) m] with z e
  exact h _ _ (fun n => e n.val n.property)

include t

include a in
theorem fibre_near_all : ∀ᶠ z in 𝓝 y, fibreSize f K z ≤ fibreSize f K y :=
  common_near (fibre_stratified t) (fun n w => w n ≤ fibreSize f K y n)
    (fibre_near_le t.proper t.coherent a)

include a in
theorem degrees_near : ∀ᶠ z in 𝓝 y, fibreDegrees f K z ⊆ fibreDegrees f K y := by
  filter_upwards [fibre_near_all t a] with z h
  rw [fibreDegrees_eq t,fibreDegrees_eq t]
  exact fun n e u => e (Nat.eq_zero_of_le_zero ((h n).trans_eq u))

include b' in
theorem profile_jump (P : (ℤ → ℕ) → Prop) (h : ∀ u v, u ≤ v → P u → P v) :
    AnalyticSubset Y.A {z | P (fibreSize f K z)} := by
  apply near_increasing (fibre_stratified t) P
  intro x
  filter_upwards [fibre_near_all t (b' x)] with z e using h _ _ e
end Oka.Grauert.AnalyticSpace.Cohomology
