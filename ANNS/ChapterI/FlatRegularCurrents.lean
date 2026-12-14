module

public import ANNS.ChapterI.FlatPrimalDifferential
public import ANNS.ChapterI.FlatGaugeLF
public import ANNS.ChapterI.OpenRegularCurrents

/-! # Actual regular currents in a global flat frame

The LF-continuous current uses the actual native test-form equivalence.
Its integrand is proved to be the intrinsic primal/dual wedge evaluated
on the inverse-chart tangent frame; both coefficient changes cancel.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (K : CompactExhaustion M) {p q : ℕ}

def flatRegularCurrent (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ))
    (α : BundleConnection.Primal.Forms A p) : StrongDual ℂ (FlatBundleCurrents.Tests A K q) :=
  (OpenEuclideanForms.regularCurrent volume (targetOpen a) b (c.flatPrimalToOpen hc A a ha α)).comp
    (c.flatTestContinuousEquiv hc A a ha hs K).toContinuousLinearMap

theorem flatRegularCurrent_apply (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ))
    (α : BundleConnection.Primal.Forms A p) (β : FlatBundleCurrents.Tests A K q) :
    c.flatRegularCurrent hc A a ha hs K b α β=
      ∫ y,ExteriorPairing.wedgeAlgebraic (c.flatPrimalToOpen hc A a ha α y)
        (c.flatToTest hc A a ha hs K β y) b :=
  OpenEuclideanForms.regularCurrent_apply volume (targetOpen a) b _ _

def flatRegularCurrentLM (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ)) :
    BundleConnection.Primal.Forms A p →ₗ[ℂ] StrongDual ℂ (FlatBundleCurrents.Tests A K q) where
  toFun := c.flatRegularCurrent hc A a ha hs K b
  map_add' α β := by
    apply ContinuousLinearMap.ext
    intro f
    change OpenEuclideanForms.regularCurrentLM volume (targetOpen a) b
      (c.flatPrimalToOpenLM hc A a ha (α+β)) (c.flatToTest hc A a ha hs K f)=_
    rw [map_add,map_add]
    rfl
  map_smul' z α := by
    apply ContinuousLinearMap.ext
    intro f
    change OpenEuclideanForms.regularCurrentLM volume (targetOpen a) b
      (c.flatPrimalToOpenLM hc A a ha (z • α)) (c.flatToTest hc A a ha hs K f)=_
    rw [map_smul,map_smul]
    rfl

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,Fin n → ℝ) x) := inferInstanceAs (NormedAddCommGroup (Fin n → ℝ))
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,Fin n → ℝ) x) := inferInstanceAs (NormedSpace ℝ (Fin n → ℝ))

theorem flatRegularCurrent_integrand (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ))
    (α : BundleConnection.Primal.Forms A p) (β : FlatBundleCurrents.Tests A K q)
    {y : Fin n → ℝ} (hy : y ∈ a.target) :
    ExteriorPairing.wedgeAlgebraic (c.flatPrimalToOpen hc A a ha α y)
      (c.flatToTest hc A a ha hs K β y) b=
        ExteriorPairing.wedgeAlgebraic (α.val (a.symm y))
          ((A.formCover (Fin q)).glue β.val (a.symm y)) (ChartTangentMaps.inverseTangent a y ∘ b) := by
  change ExteriorPairing.wedgeAlgebraic (c.flatPrimalToOpen hc A a ha α y)
    (c.flatToOpen hc A a ha β.val y) b=_
  rw [c.flatPrimalToOpen_apply hc A a ha α hy,c.flatToOpen_apply hc A a ha β.val hy]
  unfold flatPrimalCoordinate flatCoordinate
  rw [ExteriorPairing.wedge_pullback]
  change ExteriorPairing.wedgeAlgebraic (c.flatPrimalForm hc α.val (a.symm y))
    (c.flatForm hc ((A.formCover (Fin q)).glue β.val) (a.symm y)) _=_
  exact congrArg (fun L ↦ L (ChartTangentMaps.inverseTangent a y ∘ b))
    (ExteriorPairing.wedge_frame_change (c.nativeFlatEquiv (F := Fin r → ℂ) hc (a.symm y))
      (α.val (a.symm y)) ((A.formCover (Fin q)).glue β.val (a.symm y)))

end ANNS.CousinData.Cocycle
