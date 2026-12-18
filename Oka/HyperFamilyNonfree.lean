module

public import Oka.HyperPrefixRange
public import Oka.GenericCohomologyLocalFamilies

/-! The union of the nonfree loci of a locally finite family of coherent sheaves is analytic and is meagre on a reduced space. -/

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
variable {ι : Type} {M : ι → SheafOfModules.{0} Y.R}
variable (c : ∀ i, Coherent Y.R (M i)) (l : LocallyFinite (fun i => moduleSupport (M i)))

theorem nonfree_support {N : SheafOfModules.{0} Y.R} (h : Coherent Y.R N) :
    nonfree (X := Y) N ⊆ moduleSupport N := by
  intro y v
  by_contra w
  have := Principal.off_stalk Y.scalars y (L := N) w
  exact (nonfree_iff h y).mp v (inferInstance : Module.Free (Y.LocalRing y) (G Y.scalars N y))

def badFamily (Y : AnalyticSpace) (M : ι → SheafOfModules.{0} Y.R) :=
  ⋃ i, nonfree (X := Y) (M i)

include c in
theorem outside_family (y : Y) :
    y ∉ badFamily Y M ↔ ∀ i, ∃ r, LocalRank.FreeNear (M i) y r := by
  rw [badFamily,mem_iUnion,not_exists]
  exact forall_congr' fun i => (not_congr (nonfree_near (c i) y)).trans not_not

include c l

theorem family_nonfree_finite : LocallyFinite (fun i => nonfree (X := Y) (M i)) :=
  l.subset (fun i => nonfree_support (c i))

theorem family_nonfree_analytic : AnalyticSubset Y.A (badFamily Y M) :=
  Components.analytic_union _ (family_nonfree_finite c l) (fun i => nonfree_analytic (c i))

theorem family_nonfree_meagre (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    IsMeagre (badFamily Y M) :=
  Generic.meagre_union (family_nonfree_finite c l) fun i => nonfree_meagre (c i) b
end Oka.Grauert.AnalyticSpace.Cohomology
