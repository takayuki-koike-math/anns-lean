module

public import Oka.HyperDiscLoss
public import Oka.HyperDiscSize

/-! Finite tests for all partial sums on the same collection of discs. The test maps are obtained from the canonical fibre products. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 126000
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
variable {E : Set Y} (e : E ∈ 𝓝 y)

def DiscTestMap (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (γ : disc ⟶ Y) (n : ℤ) : Prop :=
  IsIso (hyperSpecialize (pullback.snd f γ) CurveSelection.center
    (changed (pullback.fst f γ) K) n)

include t e

theorem sample_discs :
    ∃ D : Set (disc ⟶ Y), D.Finite ∧
      (∀ γ ∈ D, γ.base CurveSelection.center = y ∧ range γ.base ⊆ E) ∧
      ∀ v ∈ valuesAt (fibreSize f K) y, ∃ γ ∈ D,
        curveRank unitChart (pullback.snd f γ) (changed (pullback.fst f γ) K)
          CurveSelection.center = v := by
  let I := valuesAt (fibreSize f K) y
  have w (v : I) := disc_of_profile t v.property e
  choose γ h r _ u using w
  have : Finite I := (values_finite (fibre_stratified t) y).to_subtype
  refine ⟨range γ,finite_range _,?_,fun v a => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨h i,r i⟩
  · exact ⟨_,mem_range_self (f := γ) ⟨v,a⟩,u ⟨v,a⟩ (FibreProduct.canonical _ _)⟩

include a

theorem finite_disc_test :
    ∃ D : Set (disc ⟶ Y), D.Finite ∧
      (∀ γ ∈ D, γ.base CurveSelection.center = y ∧ range γ.base ⊆ E) ∧
      ∀ n, DiscComparison f K y n ↔ ∀ γ ∈ D, DiscTestMap f K γ n := by
  obtain ⟨D,k,h,u⟩ := sample_discs t e
  refine ⟨D,k,h,fun n => ⟨fun b γ g => b γ (h γ g).1 (FibreProduct.canonical _ _),?_⟩⟩
  intro b γ v W j g σ
  subst y
  obtain ⟨r,_⟩ := K.property
  apply (disc_iso_rank t.proper t.coherent r σ a n).mpr
  obtain ⟨δ,d,z⟩ := u _ (disc_rank_value t σ CurveSelection.center)
  rw [← z, ← (h δ d).1]
  have w : ∀ i, FlatAlong f.lift (K.obj.X i) (δ.base CurveSelection.center) X.scalars := by
    rw [(h δ d).1]
    exact a
  exact (disc_iso_rank t.proper t.coherent r (FibreProduct.canonical _ _) w n).mp (b δ d)
end Oka.Grauert.AnalyticSpace.Cohomology
