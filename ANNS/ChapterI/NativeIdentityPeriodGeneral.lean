module

public import ANNS.ChapterI.NativeIdentityPeriodChart

/-! # I.8.54: actual integration on every open subset of a smooth manifold

The chart cover is constructed from the supplied smooth bundle atlas.
Its intersections may have arbitrary topology. Local chart comparison,
actual subdivision, and exact Cech rows prove that the original periods
give an isomorphism, with no supplied triangulation or good cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def periodChartCover (W : Opens M) (j : A.Index) : Opens M :=
  W ⊓ ⟨(A.chart j).source,(A.chart j).open_source⟩

theorem openPeriodCohomology_general_bijective (W : Opens M) (q : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D W q) := by
  apply openPeriodCohomology_bijective_of_relative_cover c hc A ht D W (periodChartCover c hc A W)
    (fun _ _ hx ↦ hx.1) _ _ q
  · intro x hx
    obtain ⟨j,hj⟩ := A.modelCover.covers x
    exact ⟨j,hx,hj⟩
  · intro p t k
    exact openPeriodCohomology_chart_bijective c hc A ht D
      (intersection (periodChartCover c hc A W) t) (t 0) (fun _ hx ↦ (hx 0).2) k

def openPeriodEquiv (W : Opens M) (q : ℕ) : NativeOpenFlat.Cohomology c hc A W q ≃ₗ[ℂ]
    SimplicialCochains.Cohomology (subsetSimplicial E M (W : Set M)) ℂ q :=
  LinearEquiv.ofBijective (openPeriodCohomology c hc A ht D W q)
    (openPeriodCohomology_general_bijective c hc A ht D W q)

theorem openPeriodEquiv_apply (W : Opens M) (q : ℕ) (x : NativeOpenFlat.Cohomology c hc A W q) :
    openPeriodEquiv c hc A ht D W q x=openPeriodCohomology c hc A ht D W q x := rfl

end ANNS.NativeIdentityFlat
