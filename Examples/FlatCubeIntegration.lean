import ANNS.ChapterI.FlatCubeComparison
import ANNS.ChapterI.FlatWedgePairing
import ANNS.ChapterI.NativePrimalBounds

open Bundle Set
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {n r : ℕ} {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ ANNS.CompactCube.standardDomain n)
    (c : ANNS.CousinData.Cocycle ι M (ANNS.FlatLinearGroup.LinearGroup r)) (hc : c.IsFlat)

-- No global frame, compact exhaustion or coefficient atlas is supplied.
example (k : ℕ) : letI := ANNS.DiffeomorphicCube.hausdorff f
    ANNS.FlatPrimalDeRham.Cohomology c hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc) k ≃ₗ[ℂ]
    ANNS.FlatBundleCurrents.GeometricCohomology (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc)
      (c.nativeConnection hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc))
      (c.nativeConnection_parallel hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc))
      (ANNS.DiffeomorphicCube.exhaustion f) n k :=
  ANNS.DiffeomorphicCube.flatIntegrationEquiv f c hc k

example (k : ℕ) :
    Subsingleton (ANNS.FlatPrimalDeRham.Cohomology c hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc) (k+1)) :=
  ANNS.DiffeomorphicCube.flatOrdinary_positive f c hc k

example (q : ℤ) (hq : q ≠ 0) : letI := ANNS.DiffeomorphicCube.hausdorff f
    Subsingleton (ANNS.FlatBundleCurrents.GeometricCohomology (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc)
      (c.nativeConnection hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc))
      (c.nativeConnection_parallel hc (ANNS.DiffeomorphicCube.flatAdaptedCenters f c hc))
      (ANNS.DiffeomorphicCube.exhaustion f) n q) :=
  ANNS.DiffeomorphicCube.flatCurrent_off_zero f c hc q hq

-- Dimension and rank zero are included in the public theorem signatures.
#check ANNS.CousinData.Cocycle.flatCubeZeroIntegration_intrinsic
#check ANNS.CousinData.Cocycle.flatCubeIntegrationEquiv_positive_classOf
#check ANNS.CousinData.Cocycle.flatRegularCurrent_eq_intrinsic
