module

public import Oka.HyperFibreLeast
public import Oka.ConstructibleReducedTest

/-! Constructibility of the full integer-graded hypercohomology dimension profile for ordinary fibres on a possibly nonreduced analytic base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 101000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
open AnalyticSets

include t

theorem fibre_stratified : Stratified Y (fibreSize f K) := by
  apply Constructible.of_reduced
  intro Z i _ r b
  let s := FibreProduct.canonical f i
  have p := changed_terms t s
  obtain ⟨v,_,e⟩ := (complexException_dense p b).inter_open_nonempty _ isOpen_univ r.1
  refine ⟨fibreSize (pullback.snd f i) (changed (pullback.fst f i) K) v,_,complexException_analytic p,⟨v,e⟩,fun w l => ?_⟩
  exact (funext fun n => (fibre_size_pull s w t.proper t.coherent n).symm).trans
    (fibre_equal p r l e)

theorem finite_fibre_profiles {B : Set Y} (h : IsCompact B) :
    (fibreSize f K '' B).Finite :=
  (fibre_stratified t).finite h

theorem fibre_test (P : (ℤ → ℕ) → Prop) :
    OnCompacts Y {y | P (fibreSize f K y)} :=
  (fibre_stratified t).test P

theorem fibre_level (n : ℤ) (r : ℕ) :
    OnCompacts Y {y | r ≤ fibreSize f K y n} :=
  fibre_test t (fun a => r ≤ a n)

theorem fibre_vanishing_locus :
    OnCompacts Y {y | ∀ n, fibreSize f K y n = 0} :=
  fibre_test t (fun a => ∀ n, a n = 0)
end Oka.Grauert.AnalyticSpace.Cohomology
