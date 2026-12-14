module

public import ANNS.ChapterI.FlatPrimalOpenForms

/-! # Linear full-chart equivalence for genuine primal flat-bundle forms -/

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
open ChartScalarReconstruction BundleConnection.Primal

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

def flatPrimalCoordinateLM (y : E) : Forms A p →ₗ[ℂ] (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) where
  toFun f := c.flatPrimalCoordinate hc a f.val y
  map_add' f g := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact (c.nativeFlatEquiv hc (a.symm y)).map_add _ _
  map_smul' z f := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact (c.nativeFlatEquiv hc (a.symm y)).map_smul z _

def flatPrimalToOpenLM : Forms A p →ₗ[ℂ]
    OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p where
  toFun := c.flatPrimalToOpen hc A a ha
  map_add' f g := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
    intro y hy
    change c.flatPrimalToOpen hc A a ha (f+g) y=c.flatPrimalToOpen hc A a ha f y+c.flatPrimalToOpen hc A a ha g y
    simp only [c.flatPrimalToOpen_apply hc A a ha _ hy]
    exact (c.flatPrimalCoordinateLM hc A a y).map_add f g
  map_smul' z f := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
    intro y hy
    change c.flatPrimalToOpen hc A a ha (z • f) y=z • c.flatPrimalToOpen hc A a ha f y
    simp only [c.flatPrimalToOpen_apply hc A a ha _ hy]
    exact (c.flatPrimalCoordinateLM hc A a y).map_smul z f

def flatPrimalOpenEquiv (hs : a.source=univ) : Forms A p ≃ₗ[ℂ]
    OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p :=
  { c.flatPrimalToOpenLM hc A a ha with
    invFun := c.flatPrimalFromOpen hc A a ha hs
    left_inv := c.flatPrimalFromOpen_toOpen hc A a ha hs
    right_inv := c.flatPrimalToOpen_fromOpen hc A a ha hs }

end ANNS.CousinData.Cocycle
