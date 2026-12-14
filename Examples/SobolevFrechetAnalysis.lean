module

public import ANNS.ChapterI.SmoothEllipticDecomposition

/-! General native-section results with every analytic premise explicit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.Examples.SobolevFrechetAnalysis
open SmoothBundle

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

example (k : ℕ) : Continuous (C.sobolevInclusion P k) := C.sobolevInclusion_continuous P k

example (k : ℕ) : Injective (C.sobolevInclusionCLM P k) := C.sobolevInclusionCLM_injective P k

example (k : ℕ) : DenseRange (C.sobolevInclusionCLM P k) := C.sobolevInclusionCLM_dense P k

example {m : ℕ} (Q : C.DifferentialOperator m) (hreg : C.SobolevSmoothRegularity P Q)
    (hr : IsClosed ((C.differentialSobolev P Q 0).range : Set (C.SobolevSpace P 0))) :
    IsClosed (Q.map.range : Set C.compatible) := C.differentialSmooth_range_closed P Q hreg hr

example {m : ℕ} (Q : C.DifferentialOperator m) (hreg : C.SobolevSmoothRegularity P Q) :
    Q.map.ker ≃ₗ[ℂ] (C.differentialSobolev P Q 0).ker := C.differentialSmooth_kernelEquiv P Q hreg

end ANNS.Examples.SobolevFrechetAnalysis
