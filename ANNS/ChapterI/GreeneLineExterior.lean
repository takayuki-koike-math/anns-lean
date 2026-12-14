module

public import ANNS.ChapterI.GreeneLineConnection

/-! # The flat covariant exterior derivative in every degree
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)

theorem scalar_exterior
    (η : Chart n → Chart n [⋀^Fin p]→L[ℝ] ((Fin 1 → ℂ) →L[ℂ] ℂ))
    (hη : DifferentiableAt ℝ η y) :
    extDeriv (fun t ↦ scalarFormEquiv (Chart n) (Fin p) (η t)) y =
      scalarFormEquiv (Chart n) (Fin (p+1)) (extDeriv η y) := by
  have h (u : Chart n) :
      fderiv ℝ (fun t ↦ scalarFormEquiv (Chart n) (Fin p) (η t)) y u =
        scalarFormEquiv (Chart n) (Fin p) (fderiv ℝ η y u) :=
    congrArg (fun L ↦ L u)
      ((((scalarFormEquiv (Chart n) (Fin p)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp
        y hη.hasFDerivAt).fderiv)
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,h,
    scalarFormEquiv_apply,sum_apply,smul_apply]

theorem coordinate_scalar (u : BundleConnection.Forms A p) (j : A.Index)
    (hy : y ∈ (A.chart j).target) :
    coordinate (A.chart j) (scalarForm A u) y =
      scalarFormEquiv (Chart n) (Fin p)
        (BundleConnection.coordinate A ((A.formCover (Fin p)).glue u) j y) := by
  rw [coordinate_eq_bundle A u j hy,BundleConnection.coordinate_eq_model A u j hy]
  rfl

theorem derivative_coordinate (u : BundleConnection.Forms A p) (j : A.Index)
    (hy : y ∈ (A.chart j).target) :
    coordinate (A.chart j) (scalarForm A ((Hodge.derivative A (connection A) p).map u)) y =
      extDeriv (coordinate (A.chart j) (scalarForm A u)) y := by
  change coordinate (A.chart j)
    (scalarForm A (BundleConnection.smoothD A (connection A) u)) y = _
  rw [coordinate_scalar A _ j hy,BundleConnection.smoothD_coordinate A _ u j hy,
    BundleConnection.localD_parallel A (connection A)
      (BundleConnection.locallyConstantAtlas_parallel A _) _ j hy,
    ← scalar_exterior _ (((BundleConnection.coordinate_smooth A u j).contDiffAt
      ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))]
  have he := Filter.eventually_of_mem ((A.chart j).open_target.mem_nhds hy)
    (fun _ hz ↦ coordinate_scalar A u j hz)
  exact Filter.EventuallyEq.extDeriv_eq (show coordinate (A.chart j) (scalarForm A u) =ᶠ[𝓝 y] _
    from he) |>.symm


end FlatLine

end ANNS.GreeneWu
