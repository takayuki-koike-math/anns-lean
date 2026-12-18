module

public import Oka.HyperPointDefect

/-! Computation of the specialization defect on any base on which change to the point is invertible in this degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 133000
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
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

include p l

theorem comparison_defect_stratified (n : ℤ) :
    Stratified Z (corank (hyperChange s K n)) :=
  cokernel_stratified _ (coherent_pull k (original_coherent f K p l n)).1
    (original_coherent g (changed j K)
      (fun r => proper_module s (p r)) (fun r => coherent_pull _ (l r)) n)

theorem specialDefect_from_change (z : Z) (n : ℤ)
    [IsIso (hyperChange (baseToPoint g z) (changed j K) n)] :
    specialDefect f K (k.base z) n = corank (hyperChange s K n) z := by
  let h := baseToPoint g z
  let u := h.paste_horiz s
  have e : pointIn z ≫ k = pointIn (X := Y) (k.base z) := point_unique _
  calc
    _ = corank (hyperChange (FibreProduct.canonical f (pointIn z ≫ k)) K n) star := by
      rw [e,specialDefect_eq]
    _ = corank (hyperChange u K n) star :=
      hyperChange_reselect_defect p l u (FibreProduct.canonical f (pointIn z ≫ k)) n star
    _ = _ := hyperChange_chain_defect K n s h star

theorem specialDefect_degree (n : ℤ) :
    Stratified Y (fun y => specialDefect f K y n) := by
  apply Constructible.of_agreement
  intro Z k w a b
  obtain ⟨S,h,d,e⟩ := complex_general (prefix_terms p l (n+1)) Z k w b
  obtain ⟨z,_,v⟩ := d.inter_open_nonempty _ isOpen_univ a.1
  let u := FibreProduct.canonical f k
  refine ⟨_,S,comparison_defect_stratified p l u n,h,⟨z,v⟩,?_⟩
  intro x y
  let _ := prefix_point_change p l k x n (e x y)
  exact specialDefect_from_change p l u x n
end Oka.Grauert.AnalyticSpace.Cohomology
