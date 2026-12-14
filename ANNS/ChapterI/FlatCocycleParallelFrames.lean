module

public import ANNS.ChapterI.FlatCocycleVectorBundle
public import ANNS.ChapterI.FlatBundleGeometricCurrents

/-! # Native parallel frames for an actual flat Cousin bundle

The coordinate cover is the existing countable adapted cover. Its preferred
bundle trivializations come from the original Cousin cocycle, so the actual
dual transition maps are locally constant on their actual overlaps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem native_locallyConstantFrames : BundleConnection.LocallyConstantFrames A := by
  intro j k
  let i := (c.cover (A.point j)).choose
  let l := (c.cover (A.point k)).choose
  let S := (A.coefficientCover.mixedTransition A.coefficientCover j k).source
  let f : S → ↥(c.U l ∩ c.U i) := fun y ↦
    ⟨(A.chart j).symm y,⟨A.coefficientCover.source_subset k y.property.2,
      A.coefficientCover.source_subset j ((A.chart j).map_target y.property.1)⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (A.chart j).continuousOn_symm.comp_continuous continuous_subtypeVal
      (fun y ↦ y.property.1)
  have hl := ((hc l i).comp (fun g ↦
    (ContinuousLinearMap.compL ℂ (Fin r → ℂ) (Fin r → ℂ) ℂ).flip (actionCLM g))).comp_continuous hf
  have he : (fun y : S ↦ A.coefficientCover.dualFrameChange A.coefficientCover j k y)=
      (fun y : S ↦ (ContinuousLinearMap.compL ℂ (Fin r → ℂ) (Fin r → ℂ) ℂ).flip
        (actionCLM (c.transition l i ((A.chart j).symm y)))) := by
    funext y
    apply congrArg (ContinuousLinearMap.compL ℂ (Fin r → ℂ) (Fin r → ℂ) ℂ).flip
    apply ContinuousLinearMap.ext
    intro v
    exact (c.flatVectorCore hc).localTriv_coordChange_eq i l
      ⟨(f y).property.2,(f y).property.1⟩ v
  rw [he]
  exact hl

def nativeConnection : BundleConnection.Atlas A :=
  BundleConnection.locallyConstantAtlas A (c.native_locallyConstantFrames hc A)

theorem nativeConnection_parallel : BundleConnection.ParallelFrames A (c.nativeConnection hc A) :=
  BundleConnection.locallyConstantAtlas_parallel A _

theorem nativeConnection_square (p : ℕ) :
    (BundleConnection.smoothDCLM (p := p+1) A (c.nativeConnection hc A)).comp
      (BundleConnection.smoothDCLM (p := p) A (c.nativeConnection hc A))=0 :=
  BundleConnection.locallyConstantAtlas_square A _ p

end ANNS.CousinData.Cocycle
