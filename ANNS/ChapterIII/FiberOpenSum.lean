module

public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # ANNS III.2, equation (218). Open mapping before taking a possibly non-separated quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open Set Function Topology
open scoped Topology

variable {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module ℂ E] [Module ℂ F] [Module ℂ G]
  [Module ℝ E] [Module ℝ F] [Module ℝ G]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
  [UniformSpace E] [UniformSpace F] [UniformSpace G]
  [IsUniformAddGroup E] [IsUniformAddGroup F] [IsUniformAddGroup G]
  [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] [ContinuousSMul ℝ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology G]
  [T2Space F] [PolynormableSpace ℂ E] [PolynormableSpace ℂ G]

theorem open_sum (u : E →L[ℂ] F) (v : G →L[ℂ] F) (h : Surjective (u.coprod v)) :
    Topology.IsQuotientMap (u.coprod v) := by
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : LocallyConvexSpace ℝ G := (PolynormableSpace.withSeminorms ℂ G).toLocallyConvexSpace
  have o := ANNS.FrechetOpen.isOpenMap_frechet ((u.coprod v).restrictScalars ℝ) h
  exact o.isQuotientMap (u.coprod v).continuous h

theorem transfer {Y : Type} [TopologicalSpace Y] (u : E →L[ℂ] F) (v : G →L[ℂ] F)
    (h : Surjective (u.coprod v)) (f : F → Y) (c : Continuous (f ∘ u))
    (b : ∀ x y, f (x + v y) = f x) : Continuous f := by
  apply (open_sum u v h).continuous_iff.mpr
  exact (c.comp continuous_fst).congr fun p => (b (u p.1) p.2).symm

end ANNS.ChapterIII.FiberExpansion.UnionOne
