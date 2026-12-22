module

public import Oka.HyperCurveRanks
public import Oka.HyperSimultaneousJump

/-! Along any pointed disc, a single generic profile and a single sequence of adjacent excesses govern all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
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

theorem morse_refl (d₀ : ℤ) (v : ℤ → ℕ) : Morse d₀ v v :=
  ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => by simp⟩

include t in
theorem disc_morse_frequent {g : W ⟶ disc} {k : disc ⟶ Y} (s : IsPullback j g f k)
    (z : disc) (a : ∀ i, FlatAlong f.lift (K.obj.X i) (k.base z) X.scalars) :
    ∃ᶠ w in 𝓝[≠] z, Morse d₀ (fibreSize f K (k.base z)) (fibreSize f K (k.base w)) := by
  have v := changed_terms t s
  have b : ∀ x : disc, IsReduced (disc.LocalRing x) := fun x =>
    Normalize.reduced_stalk (subspace ball) x
  let _ := changed_ge j K d₀
  have e (x : disc) : fibreSize g (changed j K) x = fibreSize f K (k.base x) :=
    funext fun n => fibre_size_pull s x t.proper t.coherent n
  refine (dense_punctured (punctured z) (complexException_dense v b)).mono ?_
  intro w h
  have c := curve_constant unitChart (changed j K) v.proper v.coherent z w
  have r := curve_morse unitChart (changed j K) v.proper v.coherent
    (changed_flat t.coherent s z a) d₀
  rw [c,curve_good_size unitChart (changed j K) v h] at r
  rw [← e z,← e w]
  exact r

include t a in
theorem near_morse :
    ∀ᶠ z in 𝓝 y, Morse d₀ (fibreSize f K y) (fibreSize f K z) := by
  apply (eventual_iff_disc (fibre_stratified t) (fun v w => Morse d₀ w v) (morse_refl d₀ _)).mpr
  intro k e
  subst y
  exact disc_morse_frequent t d₀ (FibreProduct.canonical f k) CurveSelection.center a
end Oka.Grauert.AnalyticSpace.Cohomology
