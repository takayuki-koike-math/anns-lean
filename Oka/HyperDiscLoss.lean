module

public import Oka.HyperDiscProfiles
public import Oka.HyperDiscCriterion

/-! Ranks on the disc determine the defects in every degree and hence all the specialization tests. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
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

include p l σ a₁

theorem disc_defect_eq (n : ℤ) :
    (curveExcess unitChart g (changed j K) x n : ℤ) =
      fibrePartial f K d₀ n (γ.base x) -
        partialEuler d₀ n (curveRank unitChart g (changed j K) x) := by
  let _ := changed_ge j K d₀
  rw [← partial_pull p l σ x]
  have h := curve_partial_balance unitChart (f := g) (y := x) (changed j K)
    (changed_proper p σ) (changed_coherent l j) (changed_flat l σ x a₁) d₀ n
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm))

theorem disc_iso_rank (n : ℤ) :
    IsIso (hyperSpecialize g x (changed j K) n) ↔
      partialEuler d₀ n (curveRank unitChart g (changed j K) x) =
        fibrePartial f K d₀ n (γ.base x) := by
  rw [disc_iso_iff p l σ a₁]
  have e := disc_defect_eq p l d₀ σ a₁ n
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
