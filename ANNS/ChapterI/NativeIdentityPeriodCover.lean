module

public import ANNS.ChapterI.NativeIdentityPeriodPresheaf
public import ANNS.ChapterI.SimplicialPeriodLocalComparison
public import ANNS.ChapterI.SmoothSingularRelativeComparison

/-! # Actual integration comparison glues over arbitrary open covers

The augmented rows for native forms are exact by partitions of unity.
Those for small smooth simplices are exact pointwise; actual subdivision
recovers the full cochains. No comparison map is chosen independently
of the original simplex integral.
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

theorem openPeriodCohomology_bijective_of_cover {κ : Type*} (U : κ → Opens M)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (openPeriodCohomology c hc A ht D (intersection U t) q)) (q : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D (ambient U) q) := by
  rw [← periodPresheafMap_cohomology c hc A ht D]
  apply SimplicialOpen.period_bijective_of_cover (subcomplex E M).ι U
    (NativePrimalPresheaf.presheaf A) (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (fun j V ↦ NativeOpenFlat.d_square c hc A V j)
    (periodPresheafMap c hc A ht D) (periodPresheafMap_d c hc A ht D)
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (NativePrimalPresheaf.presheaf_rows A U) hloc q
  apply SimplicialOpen.smallRestriction_ambient_bijective
  exact smooth_relative_small_bijective E M (ambient U) U
    (fun i _ hx ↦ Opens.mem_iSup.mpr ⟨i,hx⟩)
    (fun _ hx ↦ Opens.mem_iSup.mp hx) q

theorem openPeriodCohomology_bijective_of_relative_cover (W : Opens M) {κ : Type*} (U : κ → Opens M)
    (hsub : ∀ i,U i ≤ W) (hcover : ∀ x ∈ W,∃ i,x ∈ U i)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (openPeriodCohomology c hc A ht D (intersection U t) q)) (q : ℕ) :
    Bijective (openPeriodCohomology c hc A ht D W q) := by
  have he : ambient U=W := le_antisymm (iSup_le hsub) (by
    intro x hx
    exact Opens.mem_iSup.mpr (hcover x hx))
  have hh := openPeriodCohomology_bijective_of_cover c hc A ht D U hloc q
  rw [he] at hh
  exact hh

end ANNS.NativeIdentityFlat
