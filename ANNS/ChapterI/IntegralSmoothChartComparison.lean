module

public import ANNS.ChapterI.IntegralSmoothEuclideanComparison
public import ANNS.ChapterI.IntegralSimplicialFaceEquiv
public import ANNS.ChapterI.SmoothSingularChartComparison

/-! # Divisible-coefficient comparison transported through actual smooth charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial Manifold ContDiff

namespace ANNS.Integral.SmoothSingularDomains
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains

universe u v w z s
variable (F : Type s) [AddCommGroup F]
    {E : Type w} {M : Type u} {E' : Type z} {N : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (W : Opens M) (V : Opens N) (f : M → N)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ f W) (hm : MapsTo f W V)
    (g : N → M) (hg : ContMDiffOn 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ g V) (hn : MapsTo g V W)
    (hl : ∀ x ∈ W,g (f x)=x) (hr : ∀ y ∈ V,f (g y)=y)

include hf hm hg hn hl hr in
theorem ordinary_comparison_bijective (q : ℕ)
    (hV : Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E') (V : Set N)) q)) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply cohomologyPullback_bijective_of_faceEquiv F
    (fromFaceEquiv (ANNS.SmoothSingularDomains.faceEquiv W V f hf hm g hg hn hl hr))
    (fromFaceEquiv (SingularDomains.faceEquiv W V f hf.continuousOn hm g hg.continuousOn hn hl hr))
    (ordinarySubsetMap (E := E) (W : Set M)) (ordinarySubsetMap (E := E') (V : Set N)) _ q hV
  intro n a
  exact (ANNS.SmoothSingularDomains.mapSimplex_underlying W V f hf hm n a).symm

end ANNS.Integral.SmoothSingularDomains

namespace ANNS.Integral.SmoothSingular
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains

universe u v w
variable (F : Type w) [AddCommGroup F] [DivisibleBy F ℤ]
    {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (χ : OpenPartialHomeomorph M E)
    (hχ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ χ χ.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ χ.symm χ.target)
    (W : Opens M) (hW : (W : Set M) ⊆ χ.source)

include hχ hi hW in
theorem chart_ordinary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply SmoothSingularDomains.ordinary_comparison_bijective F W (OpenChartDomains.image χ W)
    χ (hχ.mono hW) _ χ.symm (hi.mono (OpenChartDomains.image_target χ W)) _ _ _ q
    (euclidean_open_ordinary_restriction_bijective F (OpenChartDomains.image χ W) q)
  · intro x hx
    exact ⟨χ.map_source (hW hx),by simpa only [Set.mem_preimage,χ.left_inv (hW hx)] using hx⟩
  · intro y hy
    exact hy.2
  · intro x hx
    exact χ.left_inv (hW hx)
  · intro y hy
    exact χ.right_inv hy.1

end ANNS.Integral.SmoothSingular
