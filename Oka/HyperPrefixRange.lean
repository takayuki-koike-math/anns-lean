module

public import Oka.HyperPrefixCoherence

/-! A finite set of total degrees works on any compact set for the complex and every prefix at once. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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

def prefixRegion (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (n : ℤ) : Set Y :=
  ⋃ m, moduleSupport (originalGroup f (prefixTo K m) n)

theorem total_region (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    moduleSupport (originalGroup f K n) ⊆ prefixRegion f K n := by
  rw [Locality.support_iso (prefixIso f K (n+1) n (by omega))]
  exact subset_iUnion (fun m => moduleSupport (originalGroup f (prefixTo K m) n)) _

include t

theorem degrees_locally_finite : LocallyFinite (prefixRegion f K) := by
  intro y
  obtain ⟨V,a,b⟩ := terms_locally_finite t y
  refine ⟨V,a,(b.image (fun x => x.1 + (x.2 : ℤ))).subset ?_⟩
  rintro n ⟨z,c,d⟩
  obtain ⟨m,h⟩ := mem_iUnion.mp c
  obtain ⟨i,q,_,e,w⟩ := prefix_witness f K m n h
  exact ⟨(i,q),⟨z,w,d⟩,e⟩

theorem prefix_compact {U : Set Y} (h : IsCompact U) :
    {n | (prefixRegion f K n ∩ U).Nonempty}.Finite :=
  (degrees_locally_finite t).finite_nonempty_inter_compact h

theorem original_locally_finite :
    LocallyFinite (fun n => moduleSupport (originalGroup f K n)) :=
  (degrees_locally_finite t).subset (total_region f K)

theorem prefix_high (m : ℤ) (y : Y) : HighImagesAt f (prefixTo K m) y := by
  obtain ⟨b,e⟩ := ((degrees_locally_finite t).point_finite y).bddAbove
  refine highImagesAt_of_support y (b+1) ?_
  intro n h a
  have u : n ≤ b := e (show y ∈ prefixRegion f K n from mem_iUnion.mpr ⟨m,a⟩)
  omega
end Oka.Grauert.AnalyticSpace.Cohomology
