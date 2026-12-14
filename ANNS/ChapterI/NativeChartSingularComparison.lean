module

public import ANNS.ChapterI.NativeOpenChartPoincare
public import ANNS.ChapterI.SingularCohomologyLocal

/-! # Local comparison with ordinary continuous singular cohomology

On a contractible adapted chart domain, evaluation in the chosen flat
frame identifies degree-zero native de Rham and ordinary singular
cohomology. Both actual positive-degree quotients vanish. The resulting
integer-linear equivalence covers every degree and explicitly retains the
frame/point normalization. This local calculation does not assert the
still-pending global ordinary singular comparison or subdivision theorem.
-/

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

def chartZeroEquiv (x : U) : Cohomology c hc A U 0 ≃ₗ[ℂ] (Fin r → ℂ) := by
  let : ContractibleSpace (Open.domain A U j) := (chartHomeomorph c hc A U j hU).symm.contractibleSpace
  exact (chartCohomologyEquiv c hc A U j hU 0).trans
    ((OpenDeRham.zeroEquiv (Open.domain A U j)).trans
      (OpenEuclideanForms.contractible_zero_equiv (Open.domain A U j) (chartHomeomorph c hc A U j hU x)))

def chartSingularEquiv (x : U) : (p : ℕ) → Cohomology c hc A U p ≃ₗ[ℤ]
    AlgebraicTopology.SingularCohomology U (Fin r → ℂ) p
  | 0 => (chartZeroEquiv c hc A U j hU x).toAddEquiv.toIntLinearEquiv.trans
      (AlgebraicTopology.singularCohomologyZeroEquiv U (Fin r → ℂ)).symm
  | p+1 => by
      let : Subsingleton (Cohomology c hc A U (p+1)) := chart_contractible_positive c hc A U j hU p
      let : Subsingleton (AlgebraicTopology.SingularCohomology U (Fin r → ℂ) (p+1)) :=
        AlgebraicTopology.singularCohomology_positive_of_contractible U (Fin r → ℂ) (p+1) (by omega)
      exact LinearEquiv.ofSubsingleton _ _

theorem chartSingularEquiv_zero_normalization (x : U) (a : Cohomology c hc A U 0) :
    AlgebraicTopology.singularCohomologyZeroEquiv U (Fin r → ℂ)
      (chartSingularEquiv c hc A U j hU x 0 a)=chartZeroEquiv c hc A U j hU x a :=
  (AlgebraicTopology.singularCohomologyZeroEquiv U (Fin r → ℂ)).apply_symm_apply _

end ANNS.NativeOpenFlat
