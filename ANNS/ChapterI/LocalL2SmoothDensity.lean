module

public import ANNS.ChapterI.LocalL2SmoothReconstruction
public import ANNS.ChapterI.CompactSmoothL2Density

/-! # Smooth sections are dense in the actual local L² quotient

Independent compact smooth approximations in the finitely many coordinate
spaces are reconstructed by the bounded right inverse to localization.
Thus density is proved on the existing quotient of measurable sections,
without assuming that quotient is a completion of the smooth sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))
    (μ : Measure E) [μ.IsAddHaarMeasure]

def compactLocalL2Data : (P.Index × Fin r → compactSubmodule E) →ₗ[ℂ] C.LocalL2JetSpace μ P :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun z ↦ (compactL2 μ).comp (LinearMap.proj z))

omit [FiniteDimensional ℝ E] [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [VectorBundle ℂ (Fin r → ℂ) B] in
theorem compactLocalL2Data_component (f : P.Index × Fin r → compactSubmodule E)
    (z : P.Index × Fin r) : C.compactLocalL2Data P μ f z=compactL2 μ (f z) := rfl

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem compactLocalL2Data_dense : DenseRange (C.compactLocalL2Data P μ) := by
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : P.Index × Fin r ↦ Lp ℂ 2 μ)).symm.surjective.denseRange).comp
    (DenseRange.piMap fun _ : P.Index × Fin r ↦ compactL2_dense μ)
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.continuous

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

theorem reconstruct_compactLocalL2Data (f : P.Index × Fin r → compactSubmodule E) :
    C.reconstructLocalL2CLM μ P (C.compactLocalL2Data P μ f)=
      C.smoothLocalL2Inclusion P μ
        (C.reconstructedSmoothFamily P (fun i a ↦ (f (i,a)).val.val)
          (fun i a ↦ smooth E ℂ (f (i,a)).val)) :=
  C.reconstruct_smoothLocalData P μ _ _ _ (fun i a ↦ compactL2_ae μ (f (i,a)))

theorem smoothLocalL2Inclusion_dense : DenseRange (C.smoothLocalL2Inclusion P μ) := by
  apply (C.reconstructLocalL2CLM_surjective μ P).denseRange.dense_of_mapsTo
    (C.reconstructLocalL2CLM μ P).continuous (C.compactLocalL2Data_dense P μ)
  rintro _ ⟨f,rfl⟩
  exact ⟨_,(C.reconstruct_compactLocalL2Data P μ f).symm⟩

end ANNS.SmoothBundle.CoordinateCover
