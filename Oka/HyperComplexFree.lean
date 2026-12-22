module

public import Oka.HyperComplexException

/-! Off the common exception the original cohomology and every truncation have finite local frames in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 111000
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
variable (e : y ∉ complexException f K)

include t e

theorem tested_free (p : PrefixIndex) :
    ∃ r, LocalRank.FreeNear (prefixFamily f K p) y r :=
  (outside_family (prefixFamily_coherent t) y).mp (fun w => e (Or.inr w)) p

theorem original_free_near (n : ℤ) :
    ∃ r, LocalRank.FreeNear (originalGroup f K n) y r := by
  obtain ⟨r,w⟩ := tested_free t e ⟨(n+1,n),le_rfl⟩
  exact ⟨r,Generic.free_of_iso (prefixIso f K (n+1) n (by omega)).symm y w⟩

theorem prefix_free_near (m n : ℤ) :
    ∃ r, LocalRank.FreeNear (originalGroup f (prefixTo K m) n) y r := by
  rcases le_or_gt m (n+1) with h|h
  · exact tested_free t e ⟨(m,n),h⟩
  obtain ⟨r,w⟩ := original_free_near t e n
  exact ⟨r,Generic.free_of_iso (prefixIso f K m n (by omega)) y w⟩

theorem prefix_flat (m : ℤ) : FlatImagesAt f (prefixTo K m) y :=
  fun n => (LocalRank.flat_iff Y.T Y.scalars _ y Y.atlas
    (window_grauert (f := f) (K := K) t.proper t.coherent _ _ n)).mpr (prefix_free_near t e m n)

theorem original_flat : FlatImagesAt f K y :=
  fun n => (LocalRank.flat_iff Y.T Y.scalars _ y Y.atlas
    (original_coherent f K t.proper t.coherent n)).mpr (original_free_near t e n)
end Oka.Grauert.AnalyticSpace.Cohomology
