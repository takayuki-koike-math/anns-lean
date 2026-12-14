module

public import ANNS.ChapterI.FlatCubeZeroComparison
public import ANNS.ChapterI.DiffeomorphicCubeData

/-! # General flat coefficients with all cube auxiliary data constructed

An actual diffeomorphism to the cube supplies contractibility, simple
connectedness, the native coefficient cover, and the compact exhaustion.
The coefficient group here is the concrete complex general linear group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.DiffeomorphicCube

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)

include f in
omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem contractible : ContractibleSpace M := by
  let := CompactCube.standardDomain_contractible n
  exact f.toHomeomorph.contractibleSpace

include f in
omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem simplyConnected : SimplyConnectedSpace M := by
  let := contractible f
  infer_instance

variable {ι : Type*} {r : ℕ} (c : CousinData.Cocycle ι M (FlatLinearGroup.LinearGroup r)) (hc : c.IsFlat)

def flatAdaptedCenters : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ)
    (c.NativeFiber (F := Fin r → ℂ) hc) := by
  letI := sigmaCompact f
  exact FlatLinearGroup.adaptedCenters c hc

def flatOrdinaryZeroEquiv : FlatPrimalDeRham.Cohomology c hc (flatAdaptedCenters f c hc) 0 ≃ₗ[ℂ] (Fin r → ℂ) := by
  letI := simplyConnected f
  letI := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeOrdinaryZeroEquiv hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f)

theorem flatOrdinary_positive (p : ℕ) :
    Subsingleton (FlatPrimalDeRham.Cohomology c hc (flatAdaptedCenters f c hc) (p+1)) := by
  let := simplyConnected f
  let := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeOrdinary_positive hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) p

def flatCurrentZeroEquiv : letI := hausdorff f
    FlatBundleCurrents.GeometricCohomology (flatAdaptedCenters f c hc)
    (c.nativeConnection hc (flatAdaptedCenters f c hc))
    (c.nativeConnection_parallel hc (flatAdaptedCenters f c hc)) (exhaustion f) n 0 ≃ₗ[ℂ] (Fin r → ℂ) := by
  letI := hausdorff f
  letI := simplyConnected f
  letI := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeGeometricZeroEquiv hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) (exhaustion f)

theorem flatCurrent_off_zero (q : ℤ) (hq : q ≠ 0) : letI := hausdorff f
    Subsingleton (FlatBundleCurrents.GeometricCohomology (flatAdaptedCenters f c hc)
      (c.nativeConnection hc (flatAdaptedCenters f c hc))
      (c.nativeConnection_parallel hc (flatAdaptedCenters f c hc)) (exhaustion f) n q) := by
  let := hausdorff f
  let := simplyConnected f
  let := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeGeometric_off_zero hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) (exhaustion f) q hq

def flatZeroIntegrationEquiv : letI := hausdorff f
    FlatPrimalDeRham.Cohomology c hc (flatAdaptedCenters f c hc) 0 ≃ₗ[ℂ]
    FlatBundleCurrents.Cohomology (flatAdaptedCenters f c hc)
      (c.nativeConnection hc (flatAdaptedCenters f c hc))
      (c.nativeConnection_parallel hc (flatAdaptedCenters f c hc)) (exhaustion f) n := by
  letI := hausdorff f
  letI := simplyConnected f
  letI := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeZeroIntegrationEquiv hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) (exhaustion f)

end ANNS.DiffeomorphicCube
