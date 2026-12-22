module

public import ANNSUedaBridge.FiniteSeparated

/-! # ANNS IV.2.27. The finite-dimensional alternative in IV.1.42. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

section Finite
variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [FiniteDimensional ℂ E]

def basisCoordinates : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv

end Finite

/-- The actual continuous linear equivalence with ℂ to the power dim H¹. -/
def standardCoordinates (P : ι → Panels C) (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
    (hs : FiniteDimensional ℂ (convergent C).HOne) :
    let _ := topology P
    let _ := group P
    let _ := convex P
    (convergent C).HOne ≃L[ℂ] (Fin (Module.finrank ℂ (convergent C).HOne) → ℂ) := by
  let _ := topology P
  let _ := group P
  let _ := convex P
  let _ := corollary_1_42 P hr hc hs
  exact basisCoordinates (convergent C).HOne

/-- In particular, in the non-separated case no finite-jet test can
detect all analytic line bundles. -/
theorem nonseparated_tests (h : ¬ @T2Space (convergent C).HOne (topology P)) (n : ℕ) :
    ∃ x : (convergent C).HOne,x ≠ 0 ∧ restriction C n x = 0 :=
  Center.proposition_2_30_ii hr hc (infinite_of_nonhausdorff P hr hc h) n

end Families

end
end ANNS.ChapterIV.JetTopology
