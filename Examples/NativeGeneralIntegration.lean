module

import ANNS.ChapterI.NativeGeneralRepresentatives
import ANNS.ChapterI.NativeGeneralCompactIntegration

/-! # I.8.53 on a general manifold: no good cover is an input

These examples use the original intrinsic integration map. The adapted
charts, local rectangle covers, current gluing, and all comparison maps are
already constructed by the library.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
open ANNS NativeFixedIntegration

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

example (W : Opens M) : ComparisonOn c hc A O K W :=
  comparisonOn_all_opens c hc A O K W

example (p q : ℕ) (h : p+q=n) : Bijective (globalCohomologyMap c hc A O K p q h) :=
  globalCohomologyMap_bijective_general c hc A O K p q h

example (p q : ℕ) (h : p+q=n)
    (T : FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) :
    ∃! a,globalCohomologyMap c hc A O K p q h a=T := by
  have H := globalCohomologyMap_bijective_general c hc A O K p q h
  obtain ⟨a,ha⟩ := H.2 T
  exact ⟨a,ha,fun b hb ↦ H.1 (hb.trans ha.symm)⟩

example [CompactSpace M] (p q : ℕ) (h : p+q=n) :
    Bijective (compactGeometricCohomologyMap c hc A O K p q h) :=
  compactGeometricCohomologyMap_bijective_general c hc A O K p q h
