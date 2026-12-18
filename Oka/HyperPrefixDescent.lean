module

public import Oka.HyperPrefixStep

/-! Comparison for an arbitrary bounded below complex by finite induction at a single degree. Flatness of the base can be replaced by stalk hypotheses on the finite prefixes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (s : IsPullback j g f k)
open Hyper.Exchange Tensor ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt
attribute [local instance] Hyper.direct_left Hyper.direct_comparison Exchange.complex_additive

open Hyper.Terms DerivedCategory
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))

theorem finite_comparison (l n : ℤ) [K.obj.IsStrictlyGE l]
    (h : ∀ i, l ≤ i → i ≤ n+1 → MixedImages f (lastCut K i) k)
    (t : ∀ i, l ≤ i → i ≤ n+1 → ∀ q, IsIso (BaseChange.change s q (K.obj.X i))) :
    IsIso (hyperChange s K n) :=
  (change_prefix s K n (n+1) (by omega)).mpr ((prefix_all s K l (n+1) h t) n)

theorem complete_comparison (h : ∀ i, MixedImages f (lastCut K i) k)
    (t : ∀ i q, IsIso (BaseChange.change s q (K.obj.X i))) :
    CommutesInAll s K := by
  obtain ⟨l,b⟩ := K.property
  exact fun n => finite_comparison s K l n (fun i _ _ => h i) (fun i _ _ => t i)

theorem prefixes_iff (h : ∀ i, MixedImages f (lastCut K i) k) :
    (∀ m, CommutesInAll s (prefixTo K m)) ↔
      ∀ i q, IsIso (BaseChange.change s q (K.obj.X i)) := by
  obtain ⟨l,b⟩ := K.property
  exact ⟨fun u i => (prefix_step s K i (h i) (u _)).mp (u i),
    fun t m => prefix_all s K l m (fun i _ _ => h i) (fun i _ _ => t i)⟩
end Oka.Grauert.AnalyticSpace.Cohomology
