module

public import Oka.HyperFamilyNonfree
public import Oka.GenericCohomologyChange
public import Oka.GenericCohomologyTransport

/-! One analytic exceptional locus for all terms, all degrees of cohomology, and the infinitely many brutal prefixes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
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

def complexException (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :=
  (⋃ i, Generic.exceptional f (K.obj.X i)) ∪ badFamily Y (prefixFamily f K)

theorem coefficient_good (e : y ∉ complexException f K) (i : ℤ) :
    y ∉ Generic.exceptional f (K.obj.X i) :=
  fun w => e (Or.inl (mem_iUnion.mpr ⟨i,w⟩))

include t

theorem complexException_analytic : AnalyticSubset Y.A (complexException f K) := by
  have h := t.locally_finite.subset (g := fun i => Generic.exceptional f (K.obj.X i))
    (fun i => Generic.exceptional_subset (t.proper i) (t.coherent i))
  exact AnalyticSets.union
    (Components.analytic_union _ h (fun i => Generic.analytic (t.proper i) (t.coherent i)))
    (family_nonfree_analytic (prefixFamily_coherent t) (prefix_locally_finite t))

theorem complexException_meagre (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    IsMeagre (complexException f K) := by
  have h := t.locally_finite.subset (g := fun i => Generic.exceptional f (K.obj.X i))
    (fun i => Generic.exceptional_subset (t.proper i) (t.coherent i))
  exact (Generic.meagre_union h (fun i => Generic.meagre (t.proper i) (t.coherent i) b)).union
    (family_nonfree_meagre (prefixFamily_coherent t) (prefix_locally_finite t) b)

theorem complexException_dense (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    Dense (complexException f K)ᶜ :=
  dense_of_mem_residual (complexException_meagre t b)
end Oka.Grauert.AnalyticSpace.Cohomology
