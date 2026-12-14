module

public import ANNS.ChapterI.ManifoldCompactStokes
public import ANNS.ChapterI.BundleExteriorProduct
public import ANNS.ChapterI.CoordinateAdjointLocal

/-! # Arbitrary-degree integration by parts for genuine bundles on manifolds

The two densities are computed by actual coordinate operators d+A∧ and their
negative-transpose duals. The scalar paired form is intrinsic. Global Stokes
proves the identity on an oriented manifold without boundary. Matrix overlap
laws are not needed for cancellation; the connection-atlas specialization is
given separately, and identifies which matrix families are connections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ExteriorPairing ExteriorFormalAdjoint ManifoldExteriorDerivative OrientedAtlasIntegral

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space p q) M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Space p q) (r := r) B)
    (Γ : C.Index → Space p q → ConnectionForms.OneForm (Space p q) (Fin r → ℂ))
    (α : FormSection (E := Space p q) (B := B) (Fin p))
    (β : DualFormSection (E := Space p q) (B := B) (Fin q))

def leftConnectionCoefficients (j : C.Index) : Space p q → ℂ :=
  leftDensity (Γ j) (C.formCoordinate α j) (C.dualFormCoordinate β j)

def rightConnectionCoefficients (j : C.Index) : Space p q → ℂ :=
  rightDensity (Γ j) (C.formCoordinate α j) (C.dualFormCoordinate β j)

variable
    (hΓ : ∀ j,ContDiffOn ℝ ∞ (Γ j) (C.chart j).target)
    (hα : ∀ j,ContDiffOn ℝ ∞ (C.formCoordinate α j) (C.chart j).target)
    (hβ : ∀ j,ContDiffOn ℝ ∞ (C.dualFormCoordinate β j) (C.chart j).target)

include hα hβ in
theorem paired_derivative_density (j : C.Index) {y : Space p q} (hy : y ∈ (C.chart j).target) :
    derivativeCoefficients C.chart (pairedSection α β) j y=
      C.leftConnectionCoefficients Γ α β j y+(-1 : ℂ)^p*C.rightConnectionCoefficients Γ α β j y := by
  have he : coordinate (C.chart j) (pairedSection α β) =ᶠ[𝓝 y]
      (fun z ↦ wedgeFinRealCLM (C.formCoordinate α j z) (C.dualFormCoordinate β j z)) := by
    filter_upwards [(C.chart j).open_target.mem_nhds hy] with z hz
    exact C.coordinate_pairedSection α β j hz
  unfold derivativeCoefficients
  rw [he.extDeriv_eq]
  exact differential_density_at (Γ j) _ _
    (((hα j).differentiableOn (by simp)).differentiableAt ((C.chart j).open_target.mem_nhds hy))
    (((hβ j).differentiableOn (by simp)).differentiableAt ((C.chart j).open_target.mem_nhds hy))

include hΓ hα hβ in
theorem connectionCoefficients_continuousOn (j : C.Index) :
    ContinuousOn (C.leftConnectionCoefficients Γ α β j) (C.chart j).target ∧
      ContinuousOn (C.rightConnectionCoefficients Γ α β j) (C.chart j).target :=
  densities_continuousOn (Γ j) _ _ (C.chart j).open_target (hΓ j) (hα j) (hβ j)

variable [IsManifold 𝓘(ℝ,Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (O : OrientedCover C.chart) (K : Compacts M) (hK : ∀ x ∉ K,β x=0)

include hΓ hα hβ hK in
theorem integral_connection_leibniz_zero :
    integral C.chart volume O K (C.leftConnectionCoefficients Γ α β)+
      (-1 : ℂ)^p*integral C.chart volume O K (C.rightConnectionCoefficients Γ α β)=0 := by
  let L := C.leftConnectionCoefficients Γ α β
  let R := C.rightConnectionCoefficients Γ α β
  have hL (j : C.Index) : LocallyIntegrableOn (L j) (C.chart j).target :=
    (C.connectionCoefficients_continuousOn Γ α β hΓ hα hβ j).1.locallyIntegrableOn
      (C.chart j).open_target.measurableSet
  have hR (j : C.Index) : LocallyIntegrableOn (((-1 : ℂ)^p • R) j) (C.chart j).target :=
    by
      change LocallyIntegrableOn (fun y ↦ (-1 : ℂ)^p*R j y) (C.chart j).target
      exact (continuousOn_const.mul (C.connectionCoefficients_continuousOn Γ α β hΓ hα hβ j).2).locallyIntegrableOn
        (C.chart j).open_target.measurableSet
  calc
    _=integral C.chart volume O K (L+(-1 : ℂ)^p • R) := by
      rw [OrientedAtlasIntegral.integral_add _ _ _ _ _ _ hL hR,OrientedAtlasIntegral.integral_smul]
      rfl
    _=integral C.chart volume O K (derivativeCoefficients C.chart (pairedSection α β)) := by
      apply OrientedAtlasIntegral.integral_congr_ae
      intro j
      filter_upwards [ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy
      exact (C.paired_derivative_density Γ α β hα hβ j hy).symm
    _=0 := manifold_compact_stokes C.chart O K (pairedSection α β)
      (C.pairedSection_coordinate_smooth α β hα hβ) (pairedSection_supported α β hK)

include hΓ hα hβ hK in
theorem integral_formal_adjoint :
    integral C.chart volume O K (C.leftConnectionCoefficients Γ α β)=
      (-1 : ℂ)^(p+1)*integral C.chart volume O K (C.rightConnectionCoefficients Γ α β) := by
  rw [pow_succ,mul_neg_one,neg_mul]
  exact eq_neg_of_add_eq_zero_left (C.integral_connection_leibniz_zero Γ α β hΓ hα hβ O K hK)

end ANNS.SmoothBundle.CoordinateCover
