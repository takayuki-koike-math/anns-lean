module

public import Oka.HyperCurveDrop
public import Oka.HyperDiscMorse

/-! The generic drop along any pointed disc, computed on an arbitrary pullback square and with only termwise hypotheses. -/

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
variable (d₀ : ℤ) [K.obj.IsStrictlyGE d₀]
attribute [local instance] disc_locally_compact disc_preconnected
variable {g : W ⟶ disc} {γ : disc ⟶ Y} (σ : IsPullback j g f γ)
variable {x : disc} (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) (γ.base x) X.scalars)

include p l

theorem partial_pull {g' : W ⟶ Z} (s : IsPullback j g' f k) (z : Z) (r n : ℤ) :
    fibrePartial g' (changed j K) r n z = fibrePartial f K r n (k.base z) :=
  partial_congr fun i _ => fibre_size_pull s z p l i

include σ a₁

theorem disc_partial_drop (n : ℤ) :
    ∃ᶠ w in 𝓝[≠] x, fibrePartial f K d₀ n (γ.base x) =
      fibrePartial f K d₀ n (γ.base w) + (curveExcess unitChart g (changed j K) x n : ℤ) := by
  let _ := changed_ge j K d₀
  have h := curve_partial_drop unitChart (f := g) (y := x) (changed j K) (changed_proper p σ)
    (changed_coherent l j) (changed_flat l σ x a₁) d₀ (punctured x) n
  refine h.mono ?_
  intro w e
  rw [← partial_pull p l σ x,← partial_pull p l σ w]
  exact e

theorem disc_iso_iff (n : ℤ) :
    IsIso (hyperSpecialize g x (changed j K) n) ↔ curveExcess unitChart g (changed j K) x n = 0 :=
  curve_comparison_defect unitChart (changed j K) (changed_proper p σ)
    (changed_coherent l j) (changed_flat l σ x a₁) n
end Oka.Grauert.AnalyticSpace.Cohomology
