module

public import ANNS.ChapterIII.FiberLimitClass

/-! # ANNS III.2.209. Degree-one cycles for a countable coherent presentation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]

theorem onto_cycles (U : I → Opens X) : Surjective (projection (X := X) M U) :=
  (Cech.boundaries (X := X) M U 1).range.mkQ_surjective

theorem quotient_cycles (U : I → Opens X) : Topology.IsQuotientMap (projection (X := X) M U) :=
  (Cech.boundaries (X := X) M U 1).range.isQuotientMap_mkQ

theorem finite_hausdorff [Countable I] (U : I → Opens X)
    (h : FiniteDimensional ℂ (quotient (X := X) M U)) : T2Space (quotient (X := X) M U) :=
  ANNS.TopologicalCohomology.finite_cohomology_t2 _ _ (Cech.zero_composite (X := X) M U 1)

theorem projection_zero (z : cycles (X := X) M U) :
    projection (X := X) M U z = 0 ↔ ∃ v, d (sheaf (X := X) M) U 0 v = z.val := by
  let e := toOrdered (X := X) M U
  rw [← map_eq_zero_iff e e.injective]
  exact cl_zero_iff (F := sheaf (X := X) M) (U := U) z.val z.property

end ANNS.ChapterIII.FiberExpansion.UnionOne
