module

public import ANNS.ChapterI.FlatSimplyConnectedFrame
public import ANNS.ChapterI.ComplexRealBundle
public import ANNS.ChapterI.BundleLocallyConstantConnection

/-! # A flat linear Cousin cocycle gives an actual native smooth vector bundle

The vector-bundle core uses exactly the original transition maps and the
same chosen index at each base point. Its underlying fiber-bundle core is
the original Cousin core. Local constancy on overlaps proves real smoothness
of the actual coordinate changes; no smoothness of an extension is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι X G) (hc : c.IsFlat)

def actionCLM (g : G) : F →L[ℂ] F :=
  ⟨(DistribMulAction.toLinearEquiv ℂ F g).toLinearMap,continuous_const_smul g⟩

def flatVectorCore : VectorBundleCore ℂ X F ι where
  baseSet := c.U
  isOpen_baseSet := c.isOpen_U
  indexAt x := (c.cover x).choose
  mem_baseSet_at x := (c.cover x).choose_spec
  coordChange i j x := actionCLM (F := F) (c.transition j i x)
  coordChange_self i x hx v := by change c.transition i i x • v=v; rw [c.transition_self i hx,one_smul]
  continuousOn_coordChange i j := by
    have h := ((hc j i).comp (actionCLM (F := F))).continuous
    rw [inter_comm (c.U j) (c.U i)] at h
    exact continuousOn_iff_continuous_domRestrict.mpr h
  coordChange_comp i j k x hx v := by
    change c.transition k j x • (c.transition j i x • v)=c.transition k i x • v
    rw [← mul_smul,c.cocycle k j i x hx.2 hx.1.2 hx.1.1]

theorem flatVectorCore_toFiberBundleCore : (c.flatVectorCore (F := F) hc).toFiberBundleCore=c.core := rfl

abbrev NativeFiber := (c.flatVectorCore (F := F) hc).Fiber

instance nativeFiberNormed (x : X) : NormedAddCommGroup (c.NativeFiber (F := F) hc x) :=
  inferInstanceAs (NormedAddCommGroup F)

instance nativeFiberComplex (x : X) : NormedSpace ℂ (c.NativeFiber (F := F) hc x) :=
  inferInstanceAs (NormedSpace ℂ F)

def nativeTotalHomeomorph : Bundle.TotalSpace F (c.NativeFiber (F := F) hc) ≃ₜ c.TotalSpace (F := F) :=
  Homeomorph.refl _

theorem nativeTotalHomeomorph_projection (z : Bundle.TotalSpace F (c.NativeFiber (F := F) hc)) :
    c.projection (c.nativeTotalHomeomorph hc z)=z.proj := rfl

theorem native_localTriv (i : ι) (z : Bundle.TotalSpace F (c.NativeFiber (F := F) hc)) :
    (c.flatVectorCore hc).localTriv i z=c.localTrivialization i (c.nativeTotalHomeomorph hc z) := rfl

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

instance nativeFiberReal (x : X) : NormedSpace ℝ (c.NativeFiber (F := F) hc x) :=
  inferInstanceAs (NormedSpace ℝ F)

instance nativeFiberTower (x : X) : IsScalarTower ℝ ℂ (c.NativeFiber (F := F) hc x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ F)

instance nativeRealVectorBundle : VectorBundle ℝ F (c.NativeFiber (F := F) hc) :=
  ANNS.ComplexBundle.realVectorBundle

end ANNS.CousinData.Cocycle

namespace ANNS.FlatFrameSmoothness

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contMDiffOn_of_locallyConstant_restrict {U : Set M} (hU : IsOpen U)
    {f : M → F} (hf : IsLocallyConstant (fun x : U ↦ f x)) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U := by
  intro x hx
  have he : f =ᶠ[𝓝 x] (fun _ ↦ f x) := by
    rw [← map_nhds_subtypeVal_eq_nhds hx (hU.mem_nhds hx)]
    exact hf.eventually_eq ⟨x,hx⟩
  exact (contMDiffAt_const.congr_of_eventuallyEq he).contMDiffWithinAt

end ANNS.FlatFrameSmoothness

namespace ANNS.CousinData.Cocycle

variable {ι E X G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι X G) (hc : c.IsFlat)

instance nativeSmoothVectorBundle : ContMDiffVectorBundle ∞ F (c.NativeFiber (F := F) hc) 𝓘(ℝ,E) where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    have h := (hc j i).comp (fun g ↦ (actionCLM (F := F) g).restrictScalars ℝ)
    rw [inter_comm (c.U j) (c.U i)] at h
    have hs := FlatFrameSmoothness.contMDiffOn_of_locallyConstant_restrict (E := E)
      (f := fun x ↦ (actionCLM (F := F) (c.transition j i x)).restrictScalars ℝ)
      ((c.isOpen_U i).inter (c.isOpen_U j)) h
    apply hs.congr
    intro x hx
    ext v
    have hr := congrArg (fun L : F →L[ℝ] F ↦ L v)
      (ANNS.ComplexBundle.coordChange_restrict ((c.flatVectorCore hc).localTriv i)
        ((c.flatVectorCore hc).localTriv j) hx)
    exact hr.symm.trans ((c.flatVectorCore hc).localTriv_coordChange_eq i j hx v)

end ANNS.CousinData.Cocycle
