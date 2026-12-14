module

public import ANNS.ChapterI.NativeChartSingularComparison
public import ANNS.ChapterI.SingularCohomologyScalars

/-! # Complex-linear local singular comparison for actual native flat forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    [ContractibleSpace U]

def chartSingularComplexEquiv (x : U) : (p : ℕ) → Cohomology c hc A U p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology U (Fin r → ℂ) p
  | 0 => (chartZeroEquiv c hc A U j hU x).trans
      (AlgebraicTopology.singularCohomologyZeroComplexEquiv U (Fin r → ℂ)).symm
  | p+1 => by
      let : Subsingleton (Cohomology c hc A U (p+1)) := chart_contractible_positive c hc A U j hU p
      let : Subsingleton (AlgebraicTopology.SingularCohomology U (Fin r → ℂ) (p+1)) :=
        AlgebraicTopology.singularCohomology_positive_of_contractible U (Fin r → ℂ) (p+1) (by omega)
      exact LinearEquiv.ofSubsingleton _ _

theorem chartSingularComplexEquiv_agrees (x : U) (p : ℕ) (a : Cohomology c hc A U p) :
    chartSingularComplexEquiv c hc A U j hU x p a=chartSingularEquiv c hc A U j hU x p a := by
  cases p with
  | zero => rfl
  | succ p =>
      let : Subsingleton (AlgebraicTopology.SingularCohomology U (Fin r → ℂ) (p+1)) :=
        AlgebraicTopology.singularCohomology_positive_of_contractible U (Fin r → ℂ) (p+1) (by omega)
      exact Subsingleton.elim _ _

end ANNS.NativeOpenFlat
