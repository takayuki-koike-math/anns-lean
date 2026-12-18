module

public import Oka.HyperFibreSquare
public import Oka.ResidueRankSequences

/-! Analytic upper levels imply constructibility for natural numbers. Application to the residue dimensions of a locally finite family of cokernels. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 99000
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

theorem nat_stratified {H : Y → ℕ}
    (h : ∀ n, AnalyticSubset Y.A {y | n ≤ H y}) : Stratified Y H := by
  apply Constructible.of_generic
  intro E e r
  let m := sInf (H '' E)
  have v : m ∈ H '' E := Nat.sInf_mem (r.1.image H)
  obtain ⟨y,u,l⟩ := v
  refine ⟨m,E ∩ {y | m+1 ≤ H y},?_,⟨inter_subset_left,fun t => ?_⟩,?_⟩
  · exact AnalyticSets.inter e (h _)
  · have b : m+1 ≤ H y := (t u).2
    omega
  rintro z ⟨a,b⟩
  have c : m ≤ H z := Nat.sInf_le (mem_image_of_mem H a)
  exact le_antisymm (Nat.le_of_not_gt (fun d => b ⟨a,d⟩)) c

theorem cokernel_stratified {P Q : SheafOfModules.{0} Y.R}
    (v : P ⟶ Q) (p : P.IsFiniteType) (q : Coherent Y.R Q) :
    Stratified Y (corank v) :=
  nat_stratified (fun n => LocalRank.analytic Y.T Y.scalars _ Y.atlas
    (RingHom.ext Y.reduce_constant) (cokernel_coherent v p q) n)

theorem shifted_coranks {ι : Type} {P Q : ι → SheafOfModules.{0} Y.R}
    (v : ∀ i, P i ⟶ Q i) (p : ∀ i, (P i).IsFiniteType) (q : ∀ i, Coherent Y.R (Q i))
    (e : LocallyFinite (fun i => moduleSupport (Q i))) :
    Stratified Y (fun y i => corank (v i) y) := by
  refine Stratified.locally_finite (J := fun i y => corank (v i) y)
    (fun i => cokernel_stratified (v i) (p i) (q i)) e ?_
  intro i x y a b
  have z (w : Y) (u : w ∉ moduleSupport (Q i)) : corank (v i) w = 0 :=
    Nat.eq_zero_of_le_zero ((corank_le (v i) (q i).1 w).trans_eq
      ((LocalRank.size_zero Y.T Y.scalars (Q i) w Y.atlas
        (RingHom.ext Y.reduce_constant) (q i).1).mpr u))
  exact (z x a).trans (z y b).symm
end Oka.Grauert.AnalyticSpace.Cohomology
