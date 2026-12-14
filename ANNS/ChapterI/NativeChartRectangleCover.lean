module

public import ANNS.ChapterI.NativeIntegrationArbitraryCover
public import ANNS.ChapterI.OpenRectangleCover
public import ANNS.ChapterI.OpenChartDomains

/-! # Constructed rectangle covers inside any adapted bundle chart

Every open subset of a chart, regardless of its topology, inherits an
actual cover with smooth-cube intersections. Consequently the original
intrinsic integration map is bijective on every such open subset.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal NativeCechForms

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

def chartRectangleCover (W : Opens M) (j : A.Index)
    (i : OpenRectangle.Index (Open.domain A W j)) : Opens M :=
  OpenChartDomains.preimage (A.chart j) (OpenRectangle.cover (Open.domain A W j) i)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem chartRectangleCover_ambient (W : Opens M) (j : A.Index)
    (hW : (W : Set M) ⊆ (A.chart j).source) :
    ambient (chartRectangleCover c hc A W j)=W := by
  change ambient (fun i ↦ OpenChartDomains.preimage (A.chart j)
    (OpenRectangle.cover (Open.domain A W j) i))=W
  rw [OpenChartDomains.preimage_ambient,OpenRectangle.cover_ambient]
  exact OpenChartDomains.preimage_image (A.chart j) W hW

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem chartRectangleCover_good (W : Opens M) (j : A.Index) (p : ℕ)
    (t : Fin (p+1) → OpenRectangle.Index (Open.domain A W j)) :
    intersection (chartRectangleCover c hc A W j) t=⊥ ∨
      HasDiffeomorphicCubeChart c hc A (intersection (chartRectangleCover c hc A W j) t) := by
  let a := OpenRectangle.lower (fun i ↦ (t i).val.1)
  let b := OpenRectangle.upper (fun i ↦ (t i).val.2)
  have he : intersection (chartRectangleCover c hc A W j) t=
      OpenChartDomains.preimage (A.chart j) (OpenRectangle.domain a b) := by
    change intersection (fun i ↦ OpenChartDomains.preimage (A.chart j)
      (OpenRectangle.cover (Open.domain A W j) i)) t=_
    rw [OpenChartDomains.preimage_intersection,OpenRectangle.cover_intersection]
  rw [he]
  by_cases hV : (OpenRectangle.domain a b : Set (Fin n → ℝ)).Nonempty
  · right
    have hab := OpenRectangle.endpoints_of_nonempty a b hV
    have ht : (OpenRectangle.domain a b : Set (Fin n → ℝ)) ⊆ (A.chart j).target := by
      intro y hy
      have hmem : y ∈ intersection (OpenRectangle.cover (Open.domain A W j)) t := by
        rw [OpenRectangle.cover_intersection]
        exact hy
      exact (OpenRectangle.cover_intersection_le (Open.domain A W j) p t hmem).1
    refine ⟨j,OpenChartDomains.preimage_source (A.chart j) _,OpenRectangle.cube a b hab,
      OpenRectangle.cube_smooth a b hab,OpenRectangle.cube_symm_smooth a b hab,?_,rfl⟩
    exact (OpenChartDomains.image_preimage (A.chart j) (OpenRectangle.domain a b) ht).symm
  · left
    have hb : OpenRectangle.domain a b=⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hV)
    rw [hb,OpenChartDomains.preimage_bot]

theorem comparisonOn_chart_domain (W : Opens M) (j : A.Index)
    (hW : (W : Set M) ⊆ (A.chart j).source) : ComparisonOn c hc A O K W := by
  have H := comparisonOn_arbitrary_diffeomorphic_cover c hc A O K (chartRectangleCover c hc A W j)
    (chartRectangleCover_good c hc A W j)
  rw [chartRectangleCover_ambient c hc A W j hW] at H
  exact H

end ANNS.NativeFixedIntegration
