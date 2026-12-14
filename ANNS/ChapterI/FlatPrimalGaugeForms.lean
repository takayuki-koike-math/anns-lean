module

public import ANNS.ChapterI.FlatGaugeCoordinates
public import ANNS.ChapterI.NativePrimalForms
public import ANNS.ChapterI.ChartScalarReconstruction

/-! # Actual primal-valued tangent forms in a global flat frame

The actual native fiber equivalence and chart derivatives identify primal forms
with their global parallel-frame coordinates, in every degree and rank.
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
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι M G) (hc : c.IsFlat)

variable {p : ℕ}

def flatPrimalForm (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
    (c.NativeFiber (F := F) hc x)) (x : M) :
    TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] F :=
  ((c.nativeFlatEquiv hc x).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap (η x)

def nativePrimalForm (θ : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] F) (x : M) :
    TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] (c.NativeFiber (F := F) hc x) :=
  (((c.nativeFlatEquiv hc x).symm.toContinuousLinearMap).restrictScalars ℝ).compContinuousAlternatingMap (θ x)

theorem flatPrimalForm_nativePrimalForm
    (θ : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ] F) :
    c.flatPrimalForm hc (c.nativePrimalForm hc θ)=θ := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.nativeFlatEquiv hc x).apply_symm_apply (θ x v)

theorem nativePrimalForm_flatPrimalForm
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x)) :
    c.nativePrimalForm hc (c.flatPrimalForm hc η)=η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.nativeFlatEquiv hc x).symm_apply_apply (η x v)

def flatPrimalCoordinate (a : OpenPartialHomeomorph M E)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x)) (y : E) : E [⋀^Fin p]→L[ℝ] F :=
  (c.flatPrimalForm hc η (a.symm y)).compContinuousLinearMap (ChartTangentMaps.inverseTangent a y)

def flatPrimalReconstruct (a : OpenPartialHomeomorph M E)
    (θ : E → E [⋀^Fin p]→L[ℝ] F) :=
  c.nativePrimalForm hc (fun x ↦ (θ (a x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x))

theorem flatPrimalCoordinate_reconstruct (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (θ : E → E [⋀^Fin p]→L[ℝ] F) {y : E} (hy : y ∈ a.target) :
    c.flatPrimalCoordinate hc a (c.flatPrimalReconstruct hc a θ) y=θ y := by
  unfold flatPrimalCoordinate flatPrimalReconstruct
  rw [flatPrimalForm_nativePrimalForm]
  apply ContinuousAlternatingMap.ext
  intro v
  change θ (a (a.symm y)) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a (a.symm y)
    (ChartTangentMaps.inverseTangent a y (v i)))=θ y v
  rw [a.right_inv hy]
  congr 1
  funext i
  exact congrArg (fun L ↦ L (v i))
    ((ChartTangentMaps.chart_mdifferentiable a ha).comp_symm_deriv hy)

theorem flatPrimalReconstruct_coordinate (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x)) {x : M} (hx : x ∈ a.source) :
    c.flatPrimalReconstruct hc a (c.flatPrimalCoordinate hc a η) x=η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (c.nativeFlatEquiv hc x).symm
    (c.nativeFlatEquiv hc (a.symm (a x)) (η (a.symm (a x))
      (fun i ↦ ChartTangentMaps.inverseTangent a (a x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)))))=η x v
  rw [a.left_inv hx]
  have hv : (fun i ↦ ChartTangentMaps.inverseTangent a (a x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (v i)))=v := by
    funext i
    exact congrArg (fun L ↦ L (v i))
      ((ChartTangentMaps.chart_mdifferentiable a ha).symm_comp_deriv hx)
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (η x) hv

theorem flatPrimalCoordinate_transition (a b : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^Fin p]→L[ℝ]
      (c.NativeFiber (F := F) hc x)) {y : E} (hy : y ∈ (a.symm.trans b).source) :
    c.flatPrimalCoordinate hc a η y=(c.flatPrimalCoordinate hc b η (a.symm.trans b y)).compContinuousLinearMap
      (fderiv ℝ (a.symm.trans b) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [flatPrimalCoordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [ChartTangentMaps.inverseTangent_transition a b ha hb hy]
  have he : b.symm (b (a.symm y))=a.symm y := b.left_inv hy.2
  change c.flatPrimalForm hc η (a.symm y) _=c.flatPrimalForm hc η (b.symm (b (a.symm y))) _
  erw [he]
  rfl

end ANNS.CousinData.Cocycle
