module

public import ANNS.ChapterI.SmoothSingularDiffeomorphismComparison
public import ANNS.ChapterI.SmoothSingularEuclideanOpenComparison
public import ANNS.ChapterI.OpenChartDomains

/-! # Actual smooth/ordinary comparison on every smooth chart subdomain

The target is the actual open chart image, not a contractible replacement.
The proved normed-space open comparison and the actual diffeomorphism
square eliminate every local comparison input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial Manifold ContDiff

namespace ANNS.SmoothSingular
open SimplicialCochains

universe u v
variable {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (χ : OpenPartialHomeomorph M E)
    (hχ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ χ χ.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ χ.symm χ.target)
    (W : Opens M) (hW : (W : Set M) ⊆ χ.source)

include hχ hi hW in
theorem chart_ordinary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply SmoothSingularDomains.ordinary_comparison_bijective W (OpenChartDomains.image χ W)
    χ (hχ.mono hW) _ χ.symm (hi.mono (OpenChartDomains.image_target χ W)) _ _ _ q
    (euclidean_open_ordinary_restriction_bijective (OpenChartDomains.image χ W) q)
  · intro x hx
    exact ⟨χ.map_source (hW hx),by simpa only [Set.mem_preimage,χ.left_inv (hW hx)] using hx⟩
  · intro y hy
    exact hy.2
  · intro x hx
    exact χ.left_inv (hW hx)
  · intro y hy
    exact χ.right_inv hy.1

end ANNS.SmoothSingular
