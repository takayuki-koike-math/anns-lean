module

public import ANNS.ChapterI.FlatGaugeCompact
public import ANNS.ChapterI.BundleFrechetEvaluation
public import ANNS.ChapterI.ChartTestContinuity

/-! # The native flat full-chart comparison is LF-continuous

Fixed-support continuity follows from point evaluations and the closed graph
theorem. The actual locally convex inductive-limit universal properties give
both continuous directions. The resulting equivalence commutes with d.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection ChartCompactForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : a.source=univ) {p : ℕ}

local instance instFlatGaugeLFModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLFModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLFModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLFFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

def flatToSupportedLM (S : Compacts M) : (A.formCover (Fin p)).supported S →ₗ[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) (chartImageCompact a hs S) where
  toFun f := ⟨c.flatToOpen hc A a ha f.val,c.flatCoordinates_contDiff hc A a ha hs f.val S.isCompact f.property,
    fun _ hy ↦ c.flatCoordinates_zero_outside hc A a ha f.val f.property hy⟩
  map_add' f g := ContDiffMapSupportedIn.ext (fun y ↦ congrArg (fun θ ↦ θ y)
    ((c.flatToOpenLM hc A a ha).map_add f.val g.val))
  map_smul' z f := ContDiffMapSupportedIn.ext (fun y ↦ congrArg (fun θ ↦ θ y)
    ((c.flatToOpenLM hc A a ha).map_smul z f.val))

theorem flatToSupported_continuous (S : Compacts M) : Continuous (c.flatToSupportedLM (p := p) hc A a ha hs S) := by
  let : IsUniformAddGroup ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_uniformAddGroup S
  let : ContinuousSMul ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_continuousSMul_real S
  let : LocallyConvexSpace ℝ ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_locallyConvex_real S
  let : CompleteSpace ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_complete S
  let : FirstCountableTopology ((A.formCover (Fin p)).supported S) := (A.formCover (Fin p)).supported_firstCountable S
  refine SmoothVectorSupported.continuous_fromFrechet (X := (A.formCover (Fin p)).supported S)
    (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ))
    (chartImageCompact a hs S) (c.flatToSupportedLM hc A a ha hs S) ?_
  intro y
  by_cases hy : y ∈ a.target
  · exact ((c.flatCoordinateCLM hc A a y).continuous.comp continuous_subtypeVal).congr
      (fun f ↦ (c.flatToOpen_apply hc A a ha f.val hy).symm)
  · exact continuous_const.congr (fun f ↦
      (OpenEuclideanForms.apply_notMem (targetOpen a) (c.flatToOpen hc A a ha f.val) hy).symm)

def flatToSupportedCLM (S : Compacts M) : (A.formCover (Fin p)).supported S →L[ℂ]
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) (chartImageCompact a hs S) :=
  ⟨c.flatToSupportedLM hc A a ha hs S,c.flatToSupported_continuous hc A a ha hs S⟩

theorem flatToTest_continuous (K : CompactExhaustion M) : Continuous (c.flatTestEquiv (p := p) hc A a ha hs K) := by
  apply ((A.formCover (Fin p)).testSpace_continuous_iff K (c.flatTestEquiv (p := p) hc A a ha hs K).toLinearMap).mpr
  intro n
  let S : Compacts M := ⟨K n,K.isCompact n⟩
  have hsub : (chartImageCompact a hs S : Set E) ⊆ targetOpen a := by
    rintro y ⟨x,_,rfl⟩
    exact a.map_source (hs ▸ mem_univ x)
  exact ((TestFunction.ofSupportedInCLM ℂ hsub).continuous.comp
    (c.flatToSupportedCLM (p := p) hc A a ha hs S).continuous).congr (fun f ↦ by
      apply TestFunction.ext
      intro y
      rfl)

def flatFromSupportedLM (K : CompactExhaustion M) (S : Compacts E) (hS : (S : Set E) ⊆ a.target) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S →ₗ[ℂ]
      (A.formCover (Fin p)).supported (a.symm '' (S : Set E)) :=
  (((A.formCover (Fin p)).forget K).toLinearMap.comp
    ((c.flatTestEquiv hc A a ha hs K).symm.toLinearMap.comp
      (TestFunction.ofSupportedInCLM ℂ hS).toLinearMap)).codRestrict _ (by
    intro θ x hx
    exact c.flatReconstruct_supported hc A a ha hs (TestFunction.ofSupportedIn hS θ) x
      (fun h ↦ hx (image_mono θ.tsupport_subset h)))

theorem flatFromSupported_evaluation (K : CompactExhaustion M) (S : Compacts E) (hS : (S : Set E) ⊆ a.target)
    (θ : SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S)
    (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) (z : c.NativeFiber (F := Fin r → ℂ) hc x) :
    formEvaluation A x v z (c.flatFromSupportedLM hc A a ha hs K S hS θ).val=
      θ (a x) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)) (c.nativeFlatEquiv hc x z) := by
  change ((A.formCover (Fin p)).glue (c.flatFromOpen hc A a ha hs
    (flatTestToOpen a (TestFunction.ofSupportedIn hS θ))) x) v z=_
  rw [c.flatFromOpen_glue]
  rfl

theorem flatFromSupported_continuous (K : CompactExhaustion M) (S : Compacts E) (hS : (S : Set E) ⊆ a.target) :
    Continuous (c.flatFromSupportedLM (p := p) hc A a ha hs K S hS) := by
  let : CompleteSpace (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S) :=
    SmoothVectorSupported.completeSpace S
  let : FirstCountableTopology (SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S) :=
    SmoothVectorSupported.firstCountable S
  apply BundleConnection.supported_continuous_fromFrechet
    (X := SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S)
    A _ (c.flatFromSupportedLM hc A a ha hs K S hS)
  intro x v z
  have h : Continuous (fun θ : SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S ↦
      θ (a x) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)) (c.nativeFlatEquiv hc x z)) :=
    (continuous_eval_const (c.nativeFlatEquiv hc x z)).comp
      ((continuous_eval_const (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i))).comp
        (continuous_eval_const (a x)))
  exact h.congr (fun θ ↦ (c.flatFromSupported_evaluation hc A a ha hs K S hS θ x v z).symm)

def flatFromSupportedCLM (K : CompactExhaustion M) (S : Compacts E) (hS : (S : Set E) ⊆ a.target) :
    SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) S →L[ℂ]
      (A.formCover (Fin p)).supported (a.symm '' (S : Set E)) :=
  ⟨c.flatFromSupportedLM hc A a ha hs K S hS,c.flatFromSupported_continuous hc A a ha hs K S hS⟩

theorem flatFromTest_continuous (K : CompactExhaustion M) : Continuous ((c.flatTestEquiv (p := p) hc A a ha hs K).symm) := by
  apply (TestFunction.continuous_iff_continuous_comp (c.flatTestEquiv (p := p) hc A a ha hs K).symm.toLinearMap).mpr
  intro S hS
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact
    (S.isCompact.image_of_continuousOn (a.continuousOn_symm.mono hS))
  exact (((A.formCover (Fin p)).stageInclusion K n).continuous.comp
    (((A.formCover (Fin p)).supportInclusion hn).continuous.comp
      (c.flatFromSupportedCLM hc A a ha hs K S hS).continuous)).congr (fun θ ↦ by
        apply Subtype.ext
        rfl)

def flatTestContinuousEquiv (K : CompactExhaustion M) : FlatBundleCurrents.Tests A K p ≃L[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p where
  toLinearEquiv := c.flatTestEquiv hc A a ha hs K
  continuous_toFun := c.flatToTest_continuous hc A a ha hs K
  continuous_invFun := c.flatFromTest_continuous hc A a ha hs K

variable [T2Space M]

theorem flatTestContinuousEquiv_d (K : CompactExhaustion M) (f : FlatBundleCurrents.Tests A K p) :
    c.flatTestContinuousEquiv hc A a ha hs K (testDCLM A (c.nativeConnection hc A) K f)=
      CompactDeRham.d (targetOpen a) p (c.flatTestContinuousEquiv hc A a ha hs K f) := by
  apply TestFunction.ext
  intro y
  change c.flatToOpen hc A a ha (smoothD A (c.nativeConnection hc A) f.val) y=_
  rw [c.flatToOpen_d]
  by_cases hy : y ∈ a.target
  · rw [OpenEuclideanForms.d_apply_mem (targetOpen a) _ hy]
    exact (ExteriorDerivative.testD_apply E ((Fin r → ℂ) →L[ℂ] ℂ) p (targetOpen a)
      (c.flatTestContinuousEquiv hc A a ha hs K f) y).symm
  · rw [OpenEuclideanForms.apply_notMem (targetOpen a) _ hy]
    exact ((CompactDeRham.d (targetOpen a) p (c.flatTestContinuousEquiv hc A a ha hs K f)).zero_on_compl hy).symm

end ANNS.CousinData.Cocycle
