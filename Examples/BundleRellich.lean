module

import ANNS.ChapterI.SobolevFredholm
import ANNS.ChapterI.SobolevSpectralGap

/-! I.8.31–34. Rellich is unconditional. The differential consequences specify their hypotheses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS SmoothBundle SmoothBundle.CoordinateCover
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)


omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
example {k l : ℕ} (h : k < l) : IsCompactOperator (C.sobolevLower P h.le) :=
  C.sobolevLower_compact P h

example (k : ℕ) (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    FiniteDimensional ℂ Q.map.ker :=
  C.smoothKernel_finite_of_estimate P Q hm he

example (k : ℕ) (hr : C.SobolevSmoothRegularity P Q) :
    (C.differentialRealization P Q k).ker = Q.map.ker.map (C.sobolevInclusion P k) :=
  C.differentialRealization_kernel_eq P Q hr k

#check CompactSobolev.rellich
#check SmoothBundle.CoordinateCover.differential_complement_estimate
#check SmoothBundle.CoordinateCover.differential_compactGreen
#check SmoothBundle.CoordinateCover.differential_spectralGap
