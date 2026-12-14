module

import ANNS.ChapterI.SmoothSingularConvexComparison
import ANNS.ChapterI.SmoothSubdivisionSmall

/-! Actual local smooth/ordinary comparison and smooth subdivision for every cover. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial
open ANNS

universe u v w

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : Convex ℝ U) (hne : U.Nonempty) (n : ℕ) :
    Function.Bijective (SSet.homologyMap (SmoothSingular.ordinarySubsetMap (E := E) U)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  SmoothSingular.convex_ordinary_homology_bijective U hU hne n

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : Convex ℝ U) (hne : U.Nonempty) (n : ℕ) :
    Function.Bijective (SimplicialCochains.cohomologyPullback ℂ
      (SmoothSingular.ordinarySubsetMap (E := E) U) n) :=
  SmoothSingular.convex_ordinary_restriction_bijective U hU hne ℂ n

example (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {κ : Type w} (U : κ → Set M)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i) (n : ℕ) :
    Function.Bijective (SimplicialCochains.cohomologyPullback ℂ (SmoothSubdivision.cover E M U).ι n) :=
  SmoothSubdivision.restriction_bijective E M U hU hcover ℂ n

example (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {κ : Type w} (U : κ → Set M)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)
    (n : ℕ) (x : SmoothSubdivision.Chains E M n) :
    ∃ N,((SmoothSubdivision.subdivision E M n)^N) x ∈
      SubcomplexChains.chains (SmoothSubdivision.cover E M U) n :=
  SmoothSubdivision.eventually_small E M U hU hcover n x
