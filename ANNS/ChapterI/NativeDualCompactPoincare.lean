module

public import ANNS.ChapterI.NativeCompactPoincareSupport
public import ANNS.ChapterI.NativeCompactSupportTopology
public import ANNS.ChapterI.FlatDualOrientation

/-! # Integral topological duality in the original native dual-form quotients

The source is the original C-infinity quotient for B-star forms. The target
is the strong dual of the original LF compact-support quotient for the dual
cocycle, hence for B-star-star forms. The same intrinsic integral defines the
map. A supplied triangulation proves finiteness and Hausdorffness; no quotient
topology is transported from the algebraic primal-form model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    {κ : Type*} (T : SimplicialStars.Triangulation M κ)

def nativeDualPoincareEquivTriangulation (p q : ℕ) (h : p+q=n) :
    c.nativeDeRham hc A p ≃ₗ[ℂ]
      Module.Dual ℂ ((c.dualLinearCocycle (r := r) hc).nativeCompactSupportDeRham
        (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q) :=
  (c.nativeDualPrimalCohomologyEquiv hc A p).trans
    (compactSupportPoincareEquivTriangulation (c.dualLinearCocycle (r := r) hc)
      (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) (c.dualOrientedCover hc A O) K T p q h)

def nativeDualPoincareContinuousEquiv (p q : ℕ) (h : p+q=n) :
    c.nativeDeRham hc A p ≃L[ℂ]
      StrongDual ℂ ((c.dualLinearCocycle (r := r) hc).nativeCompactSupportDeRham
        (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q) := by
  let := c.nativeDeRham_finite_triangulation hc A T p
  let := c.nativeDeRham_t2_of_finite hc A p
  let := (c.dualLinearCocycle (r := r) hc).nativeDeRham_finite_triangulation
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) T q
  let := (c.dualLinearCocycle (r := r) hc).nativeCompactSupportDeRham_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q
  let := (c.dualLinearCocycle (r := r) hc).nativeCompactSupportDeRham_t2_of_finite
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q
  exact ((nativeDualPoincareEquivTriangulation c hc A O K T p q h).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem nativeDualPoincareContinuousEquiv_apply (p q : ℕ) (h : p+q=n)
    (x : c.nativeDeRham hc A p)
    (y : (c.dualLinearCocycle (r := r) hc).nativeCompactSupportDeRham
      (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q) :
    nativeDualPoincareContinuousEquiv c hc A O K T p q h x y=
      nativeDualPoincareEquivTriangulation c hc A O K T p q h x y := rfl

end ANNS.NativeFixedIntegration
