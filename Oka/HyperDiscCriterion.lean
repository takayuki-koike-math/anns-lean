module

public import Oka.HyperDiscThreshold
public import Oka.HyperPartialConstancy

/-! Constancy of the signed sum is detected by the actual specialization morphism on every pointed disc, or equivalently by freeness one degree higher on those discs. -/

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

def DiscComparison (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) : Prop :=
  ∀ (γ : disc ⟶ Y), γ.base CurveSelection.center = y →
    ∀ {W : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ disc}, IsPullback j g f γ →
      IsIso (hyperSpecialize g CurveSelection.center (changed j K) n)

def DiscFree (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) : Prop :=
  ∀ (γ : disc ⟶ Y), γ.base CurveSelection.center = y →
    ∀ {W : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ disc}, IsPullback j g f γ →
      LocalRank.FreeNear (originalGroup g (changed j K) n) CurveSelection.center
        (curveRank unitChart g (changed j K) CurveSelection.center n)

include p l

theorem disc_bound_zero (n : ℤ) : DiscBound f K y n 0 ↔ DiscFree f K y (n+1) := by
  constructor
  · intro h γ e W j g σ
    exact (curve_excess_iff unitChart (changed j K) (changed_proper p σ)
      (changed_coherent l j) n).mp (Nat.eq_zero_of_le_zero (h γ e σ))
  · intro h γ e W j g σ
    exact ((curve_excess_iff unitChart (changed j K) (changed_proper p σ)
      (changed_coherent l j) n).mpr (h γ e σ)).le

include a

theorem disc_comparison_zero (n : ℤ) : DiscBound f K y n 0 ↔ DiscComparison f K y n := by
  constructor
  · intro h γ e W j g σ
    subst y
    exact (disc_iso_iff p l σ a n).mpr (Nat.eq_zero_of_le_zero (h γ rfl σ))
  · intro h γ e W j g σ
    subst y
    exact ((disc_iso_iff p l σ a n).mp (h γ rfl σ)).le

theorem partial_const_iff_disc (n : ℤ) :
    (∀ᶠ z in 𝓝 y, fibrePartial f K d₀ n z = fibrePartial f K d₀ n y) ↔
      DiscComparison f K y n := by
  rw [← disc_comparison_zero p l a,← partial_bound_iff_disc p l a d₀]
  simp only [Nat.cast_zero,add_zero]
  refine ⟨fun h => h.mono fun _ e => e.ge,fun h => ?_⟩
  have w : IntervalTerms f K d₀ (n+1) := fun i _ => ⟨p i,l i⟩
  filter_upwards [h,hyper_partial_near w (y := y) (fun i _ => a i)] with z e v
  exact le_antisymm (v n (by omega)) e
end Oka.Grauert.AnalyticSpace.Cohomology
