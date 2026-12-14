module

public import ANNS.ChapterI.FlatGaugeOpenForms

/-! # Linear maps for the flat full-chart equivalence

The pointwise map is continuous in the actual form fiber. This supplies
linear and continuous point evaluations needed for the LF comparison.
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
open ChartScalarReconstruction BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {p : ℕ}

local instance instFlatGaugeLinearModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLinearModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLinearModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeLinearFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

def flatFiberCoordinate (y : E) :
    DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) (a.symm y) →L[ℂ]
      (E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) := by
  let L : DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) (a.symm y) →ₗ[ℂ]
      (E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) :=
    { toFun := fun η ↦ (((c.nativeFlatDual hc (a.symm y)).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap η).compContinuousLinearMap
        (ChartTangentMaps.inverseTangent a y)
      map_add' := by intros; ext v z; rfl
      map_smul' := by intros; ext v z; rfl }
  refine ⟨L,?_⟩
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ChartTangentMaps.inverseTangent a y)).continuous.comp
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
      (TangentSpace 𝓘(ℝ,E) (a.symm y)) _ _ (Fin p))
        ((c.nativeFlatDual hc (a.symm y)).toContinuousLinearMap.restrictScalars ℝ)).continuous

def flatCoordinateCLM (y : E) : Forms A p →L[ℂ] (E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ)) :=
  (c.flatFiberCoordinate hc a y).comp ((A.formCover (Fin p)).globalEvaluation (a.symm y))

theorem flatCoordinateCLM_apply (y : E) (f : Forms A p) :
    c.flatCoordinateCLM hc A a y f=c.flatCoordinate hc a ((A.formCover (Fin p)).glue f) y := rfl

def flatToOpenLM : Forms A p →ₗ[ℂ]
    OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p where
  toFun := c.flatToOpen hc A a ha
  map_add' f g := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
    intro y hy
    change c.flatToOpen hc A a ha (f+g) y=c.flatToOpen hc A a ha f y+c.flatToOpen hc A a ha g y
    simp only [c.flatToOpen_apply hc A a ha _ hy]
    exact (c.flatCoordinateCLM hc A a y).map_add f g
  map_smul' z f := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
    intro y hy
    change c.flatToOpen hc A a ha (z • f) y=z • c.flatToOpen hc A a ha f y
    simp only [c.flatToOpen_apply hc A a ha _ hy]
    exact (c.flatCoordinateCLM hc A a y).map_smul z f

def flatOpenEquiv (hs : a.source=univ) : Forms A p ≃ₗ[ℂ]
    OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p :=
  { c.flatToOpenLM hc A a ha with
    invFun := c.flatFromOpen hc A a ha hs
    left_inv := c.flatFromOpen_toOpen hc A a ha hs
    right_inv := c.flatToOpen_fromOpen hc A a ha hs }

end ANNS.CousinData.Cocycle
