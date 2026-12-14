module

public import ANNS.ChapterI.FlatCocycleParallelFrames
public import ANNS.ChapterI.NativePrimalForms

/-! # The actual primal flat connection and its existing dual

Local constancy of the original Cousin cocycle proves the primal matrix
gauge law. Dualization gives precisely the native test connection.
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

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance instFlatPrimalConnectionOneGroup : NormedAddCommGroup (ConnectionForms.OneForm E (Fin r → ℂ)) := inferInstance
local instance instFlatPrimalConnectionOneComplex : NormedSpace ℂ (ConnectionForms.OneForm E (Fin r → ℂ)) := inferInstance
local instance instFlatPrimalConnectionFormGroup (p : ℕ) : NormedAddCommGroup (ConnectionForms.Form E (Fin r → ℂ) p) := inferInstance
local instance instFlatPrimalConnectionFormComplex (p : ℕ) : NormedSpace ℂ (ConnectionForms.Form E (Fin r → ℂ) p) := inferInstance

theorem native_primalFrames_locallyConstant (j k : A.Index) :
    IsLocallyConstant (fun y : (A.coefficientCover.mixedTransition A.coefficientCover j k).source ↦
      A.coefficientCover.frameChange A.coefficientCover j k y) := by
  let i := (c.cover (A.point j)).choose
  let l := (c.cover (A.point k)).choose
  let S := (A.coefficientCover.mixedTransition A.coefficientCover j k).source
  let f : S → ↥(c.U i ∩ c.U l) := fun y ↦
    ⟨(A.chart j).symm y,⟨A.coefficientCover.source_subset j ((A.chart j).map_target y.property.1),
      A.coefficientCover.source_subset k y.property.2⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (A.chart j).continuousOn_symm.comp_continuous continuous_subtypeVal
      (fun y ↦ y.property.1)
  have hl := ((hc i l).comp (fun g ↦ actionCLM (F := Fin r → ℂ) g)).comp_continuous hf
  have he : (fun y : S ↦ A.coefficientCover.frameChange A.coefficientCover j k y)=
      (fun y : S ↦ actionCLM (F := Fin r → ℂ) (c.transition i l ((A.chart j).symm y))) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    exact (c.flatVectorCore hc).localTriv_coordChange_eq l i
      ⟨(f y).property.2,(f y).property.1⟩ v
  rw [he]
  exact hl

def nativePrimalConnection : BundleConnection.PrimalAtlas A where
  matrix _ _ := 0
  smooth _ := contDiffOn_const
  gauge j k y hy u := by
    have hd := BundleConnection.fderiv_zero_of_locallyConstant_restrict
      (A.coefficientCover.mixedTransition A.coefficientCover j k).open_source
      (c.native_primalFrames_locallyConstant hc A j k) hy
    simp only [hd,zero_apply,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero,add_zero]

theorem nativePrimalConnection_dual :
    BundleConnection.dualAtlas A (c.nativePrimalConnection hc A)=c.nativeConnection hc A := by
  unfold BundleConnection.dualAtlas nativeConnection BundleConnection.locallyConstantAtlas
    BundleConnection.zeroAtlas
  congr 1
  funext j y
  exact map_zero (ConnectionForms.dualOneForm E (Fin r → ℂ))

theorem nativePrimal_localD (p : ℕ)
    (η : BundleConnection.Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) (y : E) :
    BundleConnection.Primal.localD A (c.nativePrimalConnection hc A) η j y=
      extDeriv (BundleConnection.Primal.coordinate A η j) y := by
  change extDeriv _ y + ConnectionForms.action E (Fin r → ℂ) p _ 0=extDeriv _ y
  rw [map_zero,add_zero]

end ANNS.CousinData.Cocycle
