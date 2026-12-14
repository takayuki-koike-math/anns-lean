module

public import ANNS.ChapterI.BoundaryDomainCharts
public import ANNS.ChapterI.ManifoldCompactStokes

/-! # Global Stokes for smooth regions in an oriented ambient manifold

The finite smooth partition is constructed from the ordinary chart cover.
Each localized form has compact support in one chart, where the full-space or
half-space Stokes theorem applies. Summing the actual localized exterior
derivatives proves the global identity. The boundary integral is independently
defined as the sum of outward-oriented face integrals, not as the interior
integral of d. Its partition and support independence are conclusions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BoundaryDomainCharts
open BoxFormStokes OrientedAtlasIntegral ManifoldExteriorDerivative

variable {n : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    {c : A → OpenPartialHomeomorph M (Model n)} {Ω : Set M}
    (R : BoundaryDomainCharts c Ω)

def boundarySum {K : Set M} (P : CompactSmoothPartition (E := Model n) (fun i ↦ (c i).source) K)
    (η : Section (E := Model n) (M := M) n) : ℂ :=
  ∑ j : P.Index,R.chartBoundary (P.chart j) (weightedSection (P.weight j) η)

variable [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (C : OrientedCover c)

theorem stokes_partition (K : Compacts M)
    (P : CompactSmoothPartition (E := Model n) (fun i ↦ (c i).source) (K : Set M))
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) :
    R.toRegionCharts.integral volume C K (derivativeCoefficients c η)=R.boundarySum P η := by
  classical
  let ζ : P.Index → Section (E := Model n) (M := M) n :=
    fun j ↦ weightedSection (P.weight j) η
  have hs (j : P.Index) (i : A) : ContDiffOn ℝ ∞ (coordinate (c i) (ζ j)) (c i).target :=
    weighted_coordinate_smooth (c i) (C.smooth i) (P.weight j) η (hη i)
  have hζK (j : P.Index) : ∀ x ∉ K,ζ j x=0 := by
    intro x hx
    change P.weight j x • η x=0
    rw [hηK x hx]
    ext v
    simp
  have hζL (j : P.Index) : ∀ x ∉ tsupport (P.weight j),ζ j x=0 := by
    intro x hx
    change P.weight j x • η x=0
    rw [image_eq_zero_of_notMem_tsupport hx]
    ext v
    simp
  have he : (∑ j : P.Index,ζ j)=η := by
    funext x
    ext v
    simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply]
    change (∑ j : P.Index,P.weight j x • η x v)=η x v
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ K
    · rw [P.sum_eq_one x hx,one_smul]
    · rw [hηK x hx]
      simp
  have hpieces (j : P.Index) :
      R.toRegionCharts.integral volume C K (derivativeCoefficients c (ζ j))=
        R.chartBoundary (P.chart j) (ζ j) := by
    let L : Compacts M := ⟨tsupport (P.weight j),P.compact j⟩
    rw [RegionCharts.integral_support_independent R.toRegionCharts volume C K L _
      (derivativeCoefficients_locallyIntegrable c (ζ j) (hs j))
      (derivativeCoefficients_supported c (ζ j) K.isCompact.isClosed (hζK j))
      (derivativeCoefficients_supported c (ζ j) (isClosed_tsupport _) (hζL j))
      (derivativeCoefficients_compatible c C (ζ j) (hs j))]
    exact R.single_chart_stokes C L (ζ j) (hs j) (hζL j) (P.chart j) (P.subordinate j)
  calc
    _=R.toRegionCharts.integral volume C K (∑ j : P.Index,derivativeCoefficients c (ζ j)) := by
      apply RegionCharts.integral_congr
      intro i y hy
      rw [← he]
      simpa only [Finset.sum_apply] using
        derivativeCoefficients_sum c Finset.univ ζ (fun j _ ↦ hs j) i hy
    _=∑ j : P.Index,R.toRegionCharts.integral volume C K (derivativeCoefficients c (ζ j)) :=
      RegionCharts.integral_sum R.toRegionCharts volume C Finset.univ K _
        (fun j _ ↦ derivativeCoefficients_locallyIntegrable c (ζ j) (hs j))
    _=R.boundarySum P η := Finset.sum_congr rfl (fun j _ ↦ hpieces j)

/-- The actual outward face integrals of a constructed compact partition. -/
def boundaryIntegral (K : Compacts M) (η : Section (E := Model n) (M := M) n) : ℂ :=
  R.boundarySum (compactPartition c C K) η

theorem stokes (K : Compacts M) (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) :
    R.toRegionCharts.integral volume C K (derivativeCoefficients c η)=R.boundaryIntegral C K η :=
  R.stokes_partition C K (compactPartition c C K) η hη hηK

theorem boundaryIntegral_eq_partition (K : Compacts M)
    (P : CompactSmoothPartition (E := Model n) (fun i ↦ (c i).source) (K : Set M))
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) : R.boundaryIntegral C K η=R.boundarySum P η :=
  (R.stokes C K η hη hηK).symm.trans (R.stokes_partition C K P η hη hηK)

theorem boundaryIntegral_support_independent (K L : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hK : ∀ x ∉ K,η x=0) (hL : ∀ x ∉ L,η x=0) :
    R.boundaryIntegral C K η=R.boundaryIntegral C L η := by
  rw [← R.stokes C K η hη hK,← R.stokes C L η hη hL]
  exact R.toRegionCharts.integral_support_independent volume C K L _
    (derivativeCoefficients_locallyIntegrable c η hη)
    (derivativeCoefficients_supported c η K.isCompact.isClosed hK)
    (derivativeCoefficients_supported c η L.isCompact.isClosed hL)
    (derivativeCoefficients_compatible c C η hη)

theorem boundaryIntegral_eq_chart (K : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hK : ∀ x ∉ K,η x=0) (j : A) (hKj : (K : Set M) ⊆ (c j).source) :
    R.boundaryIntegral C K η=R.chartBoundary j η :=
  (R.stokes C K η hη hK).symm.trans (R.single_chart_stokes C K η hη hK j hKj)

end ANNS.BoundaryDomainCharts
