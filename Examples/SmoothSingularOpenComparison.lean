module

import ANNS.ChapterI.SmoothSingularEuclideanOpenComparison

/-! Actual smooth/ordinary comparison on arbitrary open domains and relative covers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
open scoped Simplicial
open ANNS

universe u v w

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Opens E) (q : ℕ) :
    Function.Bijective (SimplicialCochains.cohomologyPullback ℂ
      (SmoothSingular.ordinarySubsetMap (E := E) (W : Set E)) q) :=
  SmoothSingular.euclidean_open_ordinary_restriction_bijective W q

example (n q : ℕ) (W : Opens (Fin n → ℝ)) :
    SimplicialCochains.Cohomology (SmallSingular.inSubset (Fin n → ℝ) (W : Set _) : SSet) ℂ q ≃ₗ[ℂ]
      SimplicialCochains.Cohomology (SmoothSingular.subsetSimplicial (Fin n → ℝ) (Fin n → ℝ) W) ℂ q :=
  SmoothSingular.euclideanOpenOrdinaryEquiv W q

example (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (W : Set M) {κ : Type w} (U : κ → Set M)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x ∈ W,∃ i,x ∈ U i) (q : ℕ) :
    Function.Bijective (SimplicialCochains.cohomologyPullback ℂ
      ((SmoothSubdivision.cover E M U).preimage (SmoothSingular.inSubset E M W).ι).ι q) :=
  SmoothSubdivision.relative_restriction_bijective E M W U hU hcover ℂ q
