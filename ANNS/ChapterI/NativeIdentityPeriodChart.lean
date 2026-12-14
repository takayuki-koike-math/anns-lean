module

public import ANNS.ChapterI.NativeIdentityPeriodContractible
public import ANNS.ChapterI.NativeIdentityPeriodCover
public import ANNS.ChapterI.OpenChartPreimageHomeomorph

/-! # Actual period comparison on arbitrary adapted chart domains

The domain need not be contractible. All balls contained in its actual
chart image give a constructed relative cover; nonempty intersections
are transported convex domains. Empty intersections are also included.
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

def chartPeriodCover (W : Opens M) (j : A.Index)
    (i : OpenBallCover.Index (Primal.Open.domain A W j)) : Opens M :=
  OpenChartDomains.preimage (A.chart j) (OpenBallCover.cover (Primal.Open.domain A W j) i)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem chartPeriodCover_subset (W : Opens M) (j : A.Index)
    (i : OpenBallCover.Index (Primal.Open.domain A W j)) : chartPeriodCover c hc A W j i≤W :=
  OpenChartDomains.preimage_le_of_le_image (A.chart j) W _ (OpenBallCover.cover_subset _ i)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem chartPeriodCover_covers (W : Opens M) (j : A.Index)
    (hW : (W : Set M) ⊆ (A.chart j).source) (x : M) (hx : x ∈ W) :
    ∃ i,x ∈ chartPeriodCover c hc A W j i := by
  have hy : A.chart j x ∈ Primal.Open.domain A W j := ⟨(A.chart j).map_source (hW hx),by
    change (A.chart j).symm (A.chart j x) ∈ W
    rw [(A.chart j).left_inv (hW hx)]
    exact hx⟩
  obtain ⟨i,hi⟩ := OpenBallCover.covers (Primal.Open.domain A W j) (A.chart j x) hy
  exact ⟨i,hW hx,hi⟩

theorem chartPeriodCover_intersection_bijective (W : Opens M) (j : A.Index) (p : ℕ)
    (t : Fin (p+1) → OpenBallCover.Index (Primal.Open.domain A W j)) (q : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D (intersection (chartPeriodCover c hc A W j) t) q) := by
  let V := intersection (OpenBallCover.cover (Primal.Open.domain A W j)) t
  have he : intersection (chartPeriodCover c hc A W j) t=OpenChartDomains.preimage (A.chart j) V :=
    OpenChartDomains.preimage_intersection (A.chart j) _ p t
  rw [he]
  by_cases hV : (V : Set E).Nonempty
  · let : ContractibleSpace V := (OpenBallCover.intersection_convex (Primal.Open.domain A W j) p t).contractibleSpace hV
    have htarget : (V : Set E) ⊆ (A.chart j).target := fun _ hy ↦
      (OpenBallCover.cover_subset (Primal.Open.domain A W j) (t 0) (hy 0)).1
    let : ContractibleSpace (OpenChartDomains.preimage (A.chart j) V) :=
      OpenChartDomains.preimage_contractible (A.chart j) V htarget
    exact openPeriodCohomology_contractible_bijective c hc A ht D _ j
      (OpenChartDomains.preimage_source (A.chart j) V) q
  · have hv : V=⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hV)
    rw [hv,OpenChartDomains.preimage_bot]
    exact openPeriodCohomology_empty_bijective c hc A ht D q

theorem openPeriodCohomology_chart_bijective (W : Opens M) (j : A.Index)
    (hW : (W : Set M) ⊆ (A.chart j).source) (q : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D W q) :=
  openPeriodCohomology_bijective_of_relative_cover c hc A ht D W (chartPeriodCover c hc A W j)
    (chartPeriodCover_subset c hc A W j) (chartPeriodCover_covers c hc A W j hW)
    (chartPeriodCover_intersection_bijective c hc A ht D W j) q

end ANNS.NativeIdentityFlat
