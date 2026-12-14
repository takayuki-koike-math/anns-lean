module

public import ANNS.ChapterI.FlatNativeTrivialization
public import ANNS.ChapterI.ChartScalarReconstruction

/-! # Actual dual-valued tangent forms in a global flat frame

The coefficient gauge acts contravariantly on the test coefficients. These
maps use the actual native fibers and chart derivatives. Their inverse and
transition identities include degree zero and coefficient rank zero.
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

variable {ι E M G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup F]
    [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι M G) (hc : c.IsFlat)

def nativeFlatDual (x : M) :
    (c.NativeFiber (F := F) hc x →L[ℂ] ℂ) ≃L[ℂ] (F →L[ℂ] ℂ) :=
  (c.nativeFlatEquiv hc x).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)

theorem nativeFlatDual_apply (x : M) (ℓ : c.NativeFiber (F := F) hc x →L[ℂ] ℂ) (v : F) :
    c.nativeFlatDual hc x ℓ v=ℓ ((c.nativeFlatEquiv hc x).symm v) := rfl

theorem nativeFlatDual_symm_apply (x : M) (ℓ : F →L[ℂ] ℂ)
    (v : c.NativeFiber (F := F) hc x) :
    (c.nativeFlatDual hc x).symm ℓ v=ℓ (c.nativeFlatEquiv hc x v) := rfl

variable {p : ℕ}

def flatForm (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
    (c.NativeFiber (F := F) hc x →L[ℂ] ℂ)) (x : M) :
    TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ) :=
  ((c.nativeFlatDual hc x).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap (η x)

def nativeForm (θ : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ)) (x : M) :
    TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] (c.NativeFiber (F := F) hc x →L[ℂ] ℂ) :=
  (((c.nativeFlatDual hc x).symm.toContinuousLinearMap).restrictScalars ℝ).compContinuousAlternatingMap (θ x)

theorem flatForm_nativeForm
    (θ : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ)) :
    c.flatForm hc (c.nativeForm hc θ)=θ := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.nativeFlatDual hc x).apply_symm_apply (θ x v)

theorem nativeForm_flatForm
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x →L[ℂ] ℂ)) :
    c.nativeForm hc (c.flatForm hc η)=η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.nativeFlatDual hc x).symm_apply_apply (η x v)

def flatCoordinate (a : OpenPartialHomeomorph M E)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x →L[ℂ] ℂ)) (y : E) : E [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ) :=
  (c.flatForm hc η (a.symm y)).compContinuousLinearMap (ChartTangentMaps.inverseTangent a y)

def flatReconstruct (a : OpenPartialHomeomorph M E)
    (θ : E → E [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ)) :=
  c.nativeForm hc (fun x ↦ (θ (a x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x))

theorem flatCoordinate_reconstruct (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (θ : E → E [⋀^Fin p]→L[ℝ] (F →L[ℂ] ℂ)) {y : E} (hy : y ∈ a.target) :
    c.flatCoordinate hc a (c.flatReconstruct hc a θ) y=θ y := by
  unfold flatCoordinate flatReconstruct
  rw [flatForm_nativeForm]
  apply ContinuousAlternatingMap.ext
  intro v
  change θ (a (a.symm y)) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a (a.symm y)
    (ChartTangentMaps.inverseTangent a y (v i)))=θ y v
  rw [a.right_inv hy]
  congr 1
  funext i
  exact congrArg (fun L ↦ L (v i))
    ((ChartTangentMaps.chart_mdifferentiable a ha).comp_symm_deriv hy)

theorem flatReconstruct_coordinate (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x →L[ℂ] ℂ)) {x : M} (hx : x ∈ a.source) :
    c.flatReconstruct hc a (c.flatCoordinate hc a η) x=η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (c.nativeFlatDual hc x).symm
    (c.nativeFlatDual hc (a.symm (a x)) (η (a.symm (a x))
      (fun i ↦ ChartTangentMaps.inverseTangent a (a x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)))))=η x v
  rw [a.left_inv hx]
  have hv : (fun i ↦ ChartTangentMaps.inverseTangent a (a x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)))=v := by
    funext i
    exact congrArg (fun L ↦ L (v i))
      ((ChartTangentMaps.chart_mdifferentiable a ha).symm_comp_deriv hx)
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (η x) hv

theorem flatCoordinate_transition (a b : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x →L[ℂ] ℂ)) {y : E} (hy : y ∈ (a.symm.trans b).source) :
    c.flatCoordinate hc a η y=(c.flatCoordinate hc b η (a.symm.trans b y)).compContinuousLinearMap
      (fderiv ℝ (a.symm.trans b) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [flatCoordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [ChartTangentMaps.inverseTangent_transition a b ha hb hy]
  have he : b.symm (b (a.symm y))=a.symm y := b.left_inv hy.2
  change c.flatForm hc η (a.symm y) _=c.flatForm hc η (b.symm (b (a.symm y))) _
  erw [he]
  rfl

end ANNS.CousinData.Cocycle
