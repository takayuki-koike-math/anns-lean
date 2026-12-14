module

import ANNS.ChapterI.GardingInequality

/-! ANNS I.8.36, with the geometric inner product and metric remainder. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS SmoothBundle SmoothBundle.CoordinateCover
open scoped ContDiff Manifold

open scoped Bundle
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

    {m : ℕ} (Q : C.DifferentialOperator (2*m))

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [CompactSpace M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [MeasurableSpace M] [BorelSpace M]

example (hm : 0 < m) (h : C.IsStronglyElliptic g Q) (hg : C.SmoothHermitian g) :
    ∃ c : ℝ,0 < c ∧ ∃ D : ℝ,0 < D ∧ ∀ s : C.compatible,
      c * ‖C.sobolevInclusion P m s‖^2 ≤
        (∫ p,C.pointPair g (Q.map s) s p ∂C.riemannianVolume P).re +
          D * ‖C.metricInclusion P g C.canonicalDensity s‖^2 :=
  C.garding P g Q hm h hg
