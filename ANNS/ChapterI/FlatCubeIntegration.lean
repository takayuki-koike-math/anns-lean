module

public import ANNS.ChapterI.FlatCubeGeometric
public import ANNS.ChapterI.FlatSectionPairing

/-! # The flat-coefficient cube representatives are intrinsic integrals

The current representing v is exactly integration of the genuine dual test
form evaluated on the actual smooth parallel section v. The scalar integral
is the existing partition-defined manifold integration current. No equality
of integrations or unproved continuity is supplied as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction FlatBundleCurrents

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (ht : targetOpen a=CompactCube.standardDomain n) (K : CompactExhaustion M)

theorem flatCubeIntegralClass_unique (T : cycles A (c.nativeConnection hc A) K n) :
    ∃! v : Fin r → ℂ,classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n T=
      c.flatCubeIntegralClass hc A a ha hs ht K v := by
  obtain ⟨v,hv⟩ := (c.flatCubeIntegralClass_bijective hc A a ha hs ht K).surjective
    (classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n T)
  refine ⟨v,hv.symm,?_⟩
  intro w hw
  exact (c.flatCubeIntegralClass_bijective hc A a ha hs ht K).injective (hw.symm.trans hv.symm)

theorem flatCube_exact_iff (T : cycles A (c.nativeConnection hc A) K n) :
    c.flatCubeTopEquiv hc A a ha hs ht K
      (classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n T)=0 ↔
        ∃ S : Current A K (n+1),differential A (c.nativeConnection hc A) K n S=T.val := by
  rw [LinearEquiv.map_eq_zero_iff,classOf_zero_iff]

variable [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem flatCubeIntegralCurrent_eq_intrinsic (v : Fin r → ℂ) (f : Tests A K n) :
    c.flatCubeIntegralCurrent hc A a ha hs ht K v f=
      FullChart.integrationCurrent a D ha hs (Pi.basisFun ℝ (Fin n)) volume K
        (c.flatPairTest hc A D K v f) := by
  let θ := c.flatCubeTests hc A a ha hs ht K n f
  let b : Fin n → (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let ev := (NormedSpace.inclusionInDoubleDual ℂ (Fin r → ℂ) v).restrictScalars ℝ
  have hsup : tsupport (fun y : Fin n → ℝ ↦ θ y b) ⊆ tsupport θ :=
    tsupport_comp_subset (g := fun η : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ) ↦ η b) rfl θ
  have hi : Integrable (fun y : Fin n → ℝ ↦ θ y b) :=
    ((continuous_eval_const b).comp θ.contDiff.continuous).integrable_of_hasCompactSupport
      (θ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsup)
  change ev (CompactCube.standardIntegralCLM ((Fin r → ℂ) →L[ℂ] ℂ) n θ)=_
  rw [CompactCube.standardIntegralCLM_eq_integral,FullChart.integrationCurrent_apply]
  rw [← ev.integral_comp_comm hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change θ y b v=ChartCompactForms.toTest D a ha hs K (c.flatPairTest hc A D K v f) y b
  rw [c.flatPairTest_chart hc A D a ha hs K v f]
  exact congrArg (fun η : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ) ↦ η b v)
    (c.flatCubeTests_apply hc A a ha hs ht K n f y)

theorem flatCubeIntegralCurrent_eq_of_cover {J : Type*}
    (d : J → OpenPartialHomeomorph M (Fin n → ℝ)) (O : OrientedAtlasIntegral.OrientedCover d)
    (j : J) (hj : d j=a) (v : Fin r → ℂ) (f : Tests A K n) :
    c.flatCubeIntegralCurrent hc A a ha hs ht K v f=
      ManifoldPullback.properCurrent D id contMDiff_id isProperMap_id (Pi.basisFun ℝ (Fin n)) volume d O K
        (c.flatPairTest hc A D K v f) := by
  rw [c.flatCubeIntegralCurrent_eq_intrinsic hc A a ha hs ht K D v f,
    FullChart.integrationCurrent_eq_of_cover a D ha hs (Pi.basisFun ℝ (Fin n)) volume K d O j hj]

end ANNS.CousinData.Cocycle
