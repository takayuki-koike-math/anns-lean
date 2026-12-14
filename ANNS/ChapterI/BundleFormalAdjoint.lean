module

public import ANNS.ChapterI.BundlePrimalConnection
public import ANNS.ChapterI.BundleIntegralAdjoint

/-! # I.8.22: the formal adjoint of a general bundle connection in every degree

Both covariant exterior derivatives are constructed global tangent-form
operators. The dual connection is constructed from the primal gauge law.
Their actual intrinsic form integrals obey the ANNS sign (-1)^(p+1).
The manifold is oriented and has no boundary; only the dual test form has
compact support. Arbitrary boundary-atlas Stokes is not asserted here.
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

namespace ANNS.BundleConnection
open ExteriorFormalAdjoint ExteriorPairing BoxFormStokes

def leftBasis (p q : ℕ) : Module.Basis (Fin (p+1) ⊕ Fin q) ℝ (Space p q) :=
  (Pi.basisFun ℝ (Fin (p+q+1))).reindex (ExteriorProduct.leftSumEquiv p q).symm

def rightBasis (p q : ℕ) : Module.Basis (Fin p ⊕ Fin (q+1)) ℝ (Space p q) :=
  (Pi.basisFun ℝ (Fin (p+q+1))).reindex (ExteriorProduct.rightSumEquiv p q).symm

theorem leftBasis_frame (p q : ℕ) :
    (leftBasis p q : (Fin (p+1) ⊕ Fin q) → Space p q)=frame (p+q) ∘ ExteriorProduct.leftSumEquiv p q := by
  ext i j
  simp [leftBasis,Module.Basis.reindex_apply,Pi.basisFun_apply,frame]

theorem rightBasis_frame (p q : ℕ) :
    (rightBasis p q : (Fin p ⊕ Fin (q+1)) → Space p q)=frame (p+q) ∘ ExteriorProduct.rightSumEquiv p q := by
  ext i j
  simp [rightBasis,Module.Basis.reindex_apply,Pi.basisFun_apply,frame]

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space p q) M]
    [IsManifold 𝓘(ℝ,Space p q) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space p q)]
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) B)
    (Γ : PrimalAtlas A)
    (α : Primal.Section (E := Space p q) (B := B) p)
    (β : Section (E := Space p q) (B := B) q)
    (hα : ∀ j,ContDiffOn ℝ ∞ (Primal.coordinate A α j) (A.chart j).target)
    (hβ : ∀ j,ContDiffOn ℝ ∞ (coordinate A β j) (A.chart j).target)

include hα in
theorem primal_derivative_pairing (j : A.Index) {y : Space p q} (hy : y ∈ (A.chart j).target) :
    A.coefficientCover.pairedFormCoefficients (leftBasis p q) (Primal.sectionD A Γ α) β j y=
      A.coefficientCover.leftConnectionCoefficients Γ.matrix α β j y := by
  change wedgeAlgebraic (Primal.coordinate A (Primal.sectionD A Γ α) j y) (coordinate A β j y) (leftBasis p q)=_
  rw [Primal.coordinate_sectionD A Γ α hα j hy,← coefficient_eq_wedge,leftBasis_frame]
  rfl

include hβ in
theorem dual_derivative_pairing (j : A.Index) {y : Space p q} (hy : y ∈ (A.chart j).target) :
    A.coefficientCover.pairedFormCoefficients (rightBasis p q) α (sectionD A (dualAtlas A Γ) β) j y=
      A.coefficientCover.rightConnectionCoefficients Γ.matrix α β j y := by
  change wedgeAlgebraic (Primal.coordinate A α j y) (coordinate A (sectionD A (dualAtlas A Γ) β) j y) (rightBasis p q)=_
  rw [coordinate_sectionD A (dualAtlas A Γ) β hβ j hy,← coefficient_eq_wedge,rightBasis_frame]
  rfl

variable [T2Space M] [SigmaCompactSpace M]
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : Compacts M)
    (hK : ∀ x ∉ K,β x=0)

include hα hβ hK in
theorem connection_formal_adjoint :
    A.coefficientCover.formIntegral (leftBasis p q) (Primal.sectionD A Γ α) β volume O K=
      (-1 : ℂ)^(p+1)*A.coefficientCover.formIntegral (rightBasis p q) α
        (sectionD A (dualAtlas A Γ) β) volume O K := by
  have hL : A.coefficientCover.formIntegral (leftBasis p q) (Primal.sectionD A Γ α) β volume O K=
      OrientedAtlasIntegral.integral A.chart volume O K
        (A.coefficientCover.leftConnectionCoefficients Γ.matrix α β) := by
    apply OrientedAtlasIntegral.integral_congr_ae
    intro j
    filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
    exact primal_derivative_pairing A Γ α β hα j hy
  have hR : A.coefficientCover.formIntegral (rightBasis p q) α (sectionD A (dualAtlas A Γ) β) volume O K=
      OrientedAtlasIntegral.integral A.chart volume O K
        (A.coefficientCover.rightConnectionCoefficients Γ.matrix α β) := by
    apply OrientedAtlasIntegral.integral_congr_ae
    intro j
    filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
    exact dual_derivative_pairing A Γ α β hβ j hy
  rw [hL,hR]
  exact A.coefficientCover.integral_formal_adjoint Γ.matrix α β Γ.smooth hα hβ O K hK

end ANNS.BundleConnection
