module

public import Oka.HyperPrefixSupport
public import Oka.CohomologyRowFamilies
public import Oka.RingedAnalyticBounds

/-! The supports of all the ordinary direct images of the terms form a locally finite family indexed by degree and cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 117000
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

theorem image_locally_finite {M : SheafOfModules.{0} X.R} (p : ProperSupport f.base M)
    (c : Coherent X.R M) : LocallyFinite (fun q => moduleSupport ((image f q).obj M)) := by
  intro y
  obtain ⟨V,r,w,h⟩ := (IsComplexSpace.of_space X).analytic.vanishing
    (IsComplexSpace.of_space Y).analytic (σ := f.lift.σ) f.constants p
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) y
  refine ⟨V,V.isOpen.mem_nhds w,(finite_Iio r).subset ?_⟩
  rintro q ⟨z,b,d⟩
  exact lt_of_not_ge fun l => b ⟨V,d,h Subset.rfl c q l⟩

def termRegions (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (p : ℤ × ℕ) : Set Y :=
  moduleSupport ((image f p.2).obj (K.obj.X p.1))

include t in
theorem terms_locally_finite : LocallyFinite (termRegions f K) := by
  refine Row.locally_finite_product.mpr ⟨t.locally_finite.subset ?_,?_⟩
  · intro i
    exact iUnion_subset fun q => support_direct f.lift.σ (t.proper i) q
  · intro i
    exact image_locally_finite (f := f) (M := K.obj.X i) (t.proper i) (t.coherent i)
end Oka.Grauert.AnalyticSpace.Cohomology
