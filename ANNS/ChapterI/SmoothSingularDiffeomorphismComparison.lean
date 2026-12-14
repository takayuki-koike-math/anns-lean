module

public import ANNS.ChapterI.SmoothSingularDomainFaceEquiv

/-! # The actual smooth/ordinary comparison is invariant under domain diffeomorphism

The square commutes on actual simplex values. This transports
bijectivity of the actual inclusion, rather than choosing an unrelated
isomorphism of cohomology groups.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial Manifold ContDiff

namespace ANNS.SmoothSingularDomains
open SmoothSingular SimplicialCochains

universe u v w z
variable {E : Type w} {M : Type u} {E' : Type z} {N : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (W : Opens M) (V : Opens N) (f : M → N)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ f W) (hm : MapsTo f W V)
    (g : N → M) (hg : ContMDiffOn 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ g V) (hn : MapsTo g V W)
    (hl : ∀ x ∈ W,g (f x)=x) (hr : ∀ y ∈ V,f (g y)=y)

include hf hm hg hn hl hr in
theorem ordinary_comparison_bijective (q : ℕ)
    (hV : Function.Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E') (V : Set N)) q)) :
    Function.Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply cohomologyPullback_bijective_of_faceEquiv ℂ
    (faceEquiv W V f hf hm g hg hn hl hr)
    (SingularDomains.faceEquiv W V f hf.continuousOn hm g hg.continuousOn hn hl hr)
    (ordinarySubsetMap (E := E) (W : Set M)) (ordinarySubsetMap (E := E') (V : Set N)) _ q hV
  intro n s
  exact (mapSimplex_underlying W V f hf hm n s).symm

end ANNS.SmoothSingularDomains
