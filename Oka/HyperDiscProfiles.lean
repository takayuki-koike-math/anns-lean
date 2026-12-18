module

public import Oka.HyperDiscDrop
public import Oka.CurveSelectValues

/-! The full simultaneous rank profiles of disc pullbacks at a point are precisely the fibre profiles attained in every neighbourhood. Every profile has a disc with prescribed small image. -/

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
variable {g : W ⟶ disc} {γ : disc ⟶ Y} (σ : IsPullback j g f γ)
variable {x : disc} (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) (γ.base x) X.scalars)

include t

include σ in
theorem disc_rank_frequent (x : disc) :
    ∃ᶠ w in 𝓝[≠] x,
      fibreSize f K (γ.base w) = curveRank unitChart g (changed j K) x := by
  have v := changed_terms t σ
  have b : ∀ z : disc, IsReduced (disc.LocalRing z) := fun z =>
    Normalize.reduced_stalk (subspace ball) z
  refine (dense_punctured (punctured x) (complexException_dense v b)).mono ?_
  intro w e
  have h := curve_constant unitChart (changed j K) v.proper v.coherent x w
  rw [h, curve_good_size unitChart (changed j K) v e]
  exact funext fun n => (fibre_size_pull σ w t.proper t.coherent n).symm

include σ in
theorem disc_rank_value (x : disc) :
    curveRank unitChart g (changed j K) x ∈ valuesAt (fibreSize f K) (γ.base x) := by
  have w : Tendsto γ.base (𝓝[≠] x) (𝓝 (γ.base x)) :=
    γ.base.hom.continuous.continuousAt.continuousWithinAt
  apply mem_closure_iff_frequently.mpr
  exact fun h => disc_rank_frequent t σ x (w.eventually h)

theorem disc_of_profile {v : ℤ → ℕ} (h : v ∈ valuesAt (fibreSize f K) y)
    {E : Set Y} (e : E ∈ 𝓝 y) :
    ∃ γ : disc ⟶ Y, γ.base CurveSelection.center = y ∧ range γ.base ⊆ E ∧
      (∀ z, z ≠ CurveSelection.center → fibreSize f K (γ.base z) = v) ∧
      ∀ {W : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ disc}, IsPullback j g f γ →
        curveRank unitChart g (changed j K) CurveSelection.center = v := by
  obtain ⟨γ,h,r,u⟩ := values_disc (fibre_stratified t) h e
  refine ⟨γ,h,r,u,?_⟩
  intro W j g σ
  obtain ⟨z,b,c⟩ := ((disc_rank_frequent t σ CurveSelection.center).and_eventually
    eventually_mem_nhdsWithin).exists
  exact b.symm.trans (u z c)
end Oka.Grauert.AnalyticSpace.Cohomology
