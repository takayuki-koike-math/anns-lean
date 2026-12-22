module

public import ANNS.ChapterIII.FiberQuotientOne

/-! # ANNS III.2.209. The quotient topology coincides with a Hausdorff finite-dimensional realization. -/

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

variable [Countable I] {D : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [IsTopologicalAddGroup D] [ContinuousSMul ℂ D] [FiniteDimensional ℂ D] [T2Space D]

def finiteIso (e : quotient (X := X) M U ≃ₗ[ℂ] D) :
    quotient (X := X) M U ≃L[ℂ] D := by
  let t : FiniteDimensional ℂ (quotient (X := X) M U) := FiniteDimensional.of_injective _ e.injective
  let : T2Space (quotient (X := X) M U) := finite_hausdorff (X := X) M U t
  exact e.toContinuousLinearEquiv

theorem finite_quotient_map (e : quotient (X := X) M U ≃ₗ[ℂ] D) :
    Topology.IsQuotientMap (e ∘ projection (X := X) M U) :=
  (finiteIso (X := X) M e).toHomeomorph.isQuotientMap.comp (quotient_cycles (X := X) M U)

end ANNS.ChapterIII.FiberExpansion.UnionOne
