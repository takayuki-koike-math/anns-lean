module

import ANNS.ChapterI.NativeChartSingularComparison
import ANNS.ChapterI.SingularCohomologyLocal

/-! # Local comparison with ordinary continuous singular cohomology

On a contractible adapted chart domain, evaluation in the chosen flat
frame identifies degree-zero native de Rham and ordinary singular
cohomology. Both actual positive-degree quotients vanish. The resulting
integer-linear equivalence covers every degree and explicitly retains the
frame/point normalization. This local calculation does not assert the
still-pending global ordinary singular comparison or subdivision theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

open ANNS
open ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    [ContractibleSpace U]

-- Ordinary continuous singular cohomology, with the chosen local flat frame.
-- This local calculation requires no Hausdorff or sigma-compact hypothesis on M.
example (x : U) (m : ℕ) : Cohomology c hc A U m ≃ₗ[ℤ]
    AlgebraicTopology.SingularCohomology U (Fin r → ℂ) m :=
  chartSingularEquiv c hc A U j hU x m

example (m : ℕ) (a : Open.Space A U (m+1)) (ha : d c hc A U (m+1) a=0) :
    ∃ b : Open.Space A U m,d c hc A U m b=a :=
  chart_contractible_primitive c hc A U j hU m a ha

-- The degree-zero comparison has an explicit evaluation normalization.
example (x : U) (a : Cohomology c hc A U 0) :
    AlgebraicTopology.singularCohomologyZeroEquiv U (Fin r → ℂ)
      (chartSingularEquiv c hc A U j hU x 0 a)=chartZeroEquiv c hc A U j hU x a :=
  chartSingularEquiv_zero_normalization c hc A U j hU x a
