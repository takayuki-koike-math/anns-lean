module

public import ANNS.ChapterI.BundleFormalAdjoint
public import ANNS.ChapterI.AdaptedFormCurrents

/-! # The current connection extends the actual smooth bundle connection

For a smooth primal form the signed transpose on the actual test-section LF
space agrees with the regular current of its constructed covariant derivative.
Compact support is used only for the test form, and is preserved by its dual
connection. This proves the extension claim rather than defining it by fiat.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection
open ExteriorFormalAdjoint

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space p q) M]
    [IsManifold 𝓘(ℝ,Space p q) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space p q)]
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) B)
    (Γ : PrimalAtlas A) (α : Primal.Section (E := Space p q) (B := B) p)
    (hα : ∀ j,ContDiffOn ℝ ∞ (Primal.coordinate A α j) (A.chart j).target)
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

local instance {k : ℕ} : NormedAddCommGroup (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance {k : ℕ} : NormedSpace ℂ (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance {k : ℕ} : NormedSpace ℝ (DualFormBundle.Model (E := Space p q) (Fin r → ℂ) (Fin k)) := inferInstance
local instance {k : ℕ} : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := Space p q) B (Fin k) x) := fun _ ↦ inferInstance

include hα in
omit [T2Space M] [SigmaCompactSpace M] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Space p q)] in
theorem primal_locallyIntegrable (j : A.Index) :
    LocallyIntegrableOn (Primal.coordinate A α j) (A.chart j).target :=
  (hα j).continuousOn.locallyIntegrableOn (A.chart j).open_target.measurableSet

include hα in
omit [T2Space M] [SigmaCompactSpace M] in
theorem primalD_locallyIntegrable (j : A.Index) :
    LocallyIntegrableOn (Primal.coordinate A (Primal.sectionD A Γ α) j) (A.chart j).target :=
  (Primal.sectionD_coordinate_smooth A Γ α hα j).continuousOn.locallyIntegrableOn
    (A.chart j).open_target.measurableSet

theorem regular_current_connection (K : CompactExhaustion M) :
    currentConnection (p := q) A Γ K p
        (A.formCurrent (rightBasis p q) α volume (primal_locallyIntegrable A α hα) O K)=
      A.formCurrent (leftBasis p q) (Primal.sectionD A Γ α) volume
        (primalD_locallyIntegrable A Γ α hα) O K := by
  apply ContinuousLinearMap.ext
  intro f
  let C := A.formCover (Fin q)
  let L := C.sectionCarrier f
  have hf := C.sectionCarrier_supported f
  have hDf : (testDCLM A (dualAtlas A Γ) K f).val ∈
      (A.formCover (Fin (q+1))).supported L :=
    smoothD_supported A (dualAtlas A Γ) L.isCompact.isClosed f.val hf
  rw [currentConnection_apply,A.formCurrent_apply _ _ _ _ _ K _ L hDf,
    A.formCurrent_apply _ _ _ _ _ K f L hf]
  change (-1 : ℂ)^(p+1)*A.coefficientCover.formIntegral (rightBasis p q) α
      ((A.formCover (Fin (q+1))).glue (smoothD A (dualAtlas A Γ) f.val)) volume O L=_
  rw [smoothD_glue]
  exact (connection_formal_adjoint A Γ α (C.glue f.val) hα (coordinate_smooth A f.val) O L hf).symm

end ANNS.BundleConnection
