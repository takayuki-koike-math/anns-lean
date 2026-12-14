module

public import ANNS.ChapterI.NativeDualComplex
public import ANNS.ChapterI.CohomologyHausdorffRange

/-! # The original quotient topology is Hausdorff in the finite-dimensional case

These are the original Frechet form spaces and their original quotient
topologies. No topology is transported from the primal cohomology model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance nativeDualHausdorff1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualHausdorff2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualHausdorff3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualHausdorff4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualHausdorff5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance nativeDualHausdorff6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance nativeDualHausdorff7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance nativeDualHausdorff8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance nativeDualHausdorff9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace

theorem nativeDeRham_t2_of_finite (p : ℕ) [FiniteDimensional ℂ (c.nativeDeRham hc A p)] :
    T2Space (c.nativeDeRham hc A p) := by
  cases p with
  | zero => change T2Space (smoothDCLM (p := 0) A (c.nativeConnection hc A)).ker; infer_instance
  | succ p =>
    exact TopologicalCohomology.finite_cohomology_t2
      (smoothDCLM (p := p) A (c.nativeConnection hc A))
      (smoothDCLM (p := p+1) A (c.nativeConnection hc A)) (c.nativeConnection_square hc A p)

theorem nativeDualD_range_closed_of_finite (p : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A (p+1))] :
    IsClosed ((smoothDCLM (p := p) A (c.nativeConnection hc A)).range : Set (Forms A (p+1))) :=
  TopologicalCohomology.range_closed_of_finite_cohomology
    (smoothDCLM (p := p) A (c.nativeConnection hc A))
    (smoothDCLM (p := p+1) A (c.nativeConnection hc A)) (c.nativeConnection_square hc A p)

end ANNS.CousinData.Cocycle
