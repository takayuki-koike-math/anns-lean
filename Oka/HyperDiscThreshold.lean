module

public import Oka.HyperDiscDrop

/-! A neighbourhood lower bound for the partial Euler sum is equivalent to an upper bound for every pointed disc defect. This measures every possible drop, including at nonreduced base points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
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

def DiscBound (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) (b : ℕ) : Prop :=
  ∀ (γ : disc ⟶ Y), γ.base CurveSelection.center = y →
    ∀ {W : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ disc}, IsPullback j g f γ →
      curveExcess unitChart g (changed j K) CurveSelection.center n ≤ b

include p l

theorem partial_stratified (n : ℤ) : Stratified Y (fibrePartial f K d₀ n) :=
  hyper_partial_stratified (u := n+1) (fun i _ => ⟨p i,l i⟩) (by omega)

include a

theorem partial_bound_iff_disc (n : ℤ) (b : ℕ) :
    (∀ᶠ z in 𝓝 y, fibrePartial f K d₀ n y ≤ fibrePartial f K d₀ n z + (b : ℤ)) ↔
      DiscBound f K y n b := by
  constructor
  · intro h γ e W j g σ
    subst y
    have w : Tendsto γ.base (𝓝[≠] CurveSelection.center) (𝓝 (γ.base CurveSelection.center)) :=
      γ.base.hom.continuous.continuousAt.continuousWithinAt
    obtain ⟨z,m,v⟩ := ((disc_partial_drop p l d₀ σ a n).and_eventually (w.eventually h)).exists
    omega
  · intro h
    apply (eventual_iff_disc (partial_stratified p l d₀ n)
      (fun v w => w ≤ v + (b : ℤ)) (by omega)).mpr
    intro γ e
    subst y
    have q := FibreProduct.canonical f γ
    have u := h γ rfl q
    exact (disc_partial_drop p l d₀ q a n).mono fun z t => t.le.trans
      (add_le_add_right (Int.ofNat_le.mpr u) _)
end Oka.Grauert.AnalyticSpace.Cohomology
