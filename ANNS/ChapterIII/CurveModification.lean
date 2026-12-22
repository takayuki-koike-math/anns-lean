module

public import ANNS.ChapterIII.CurvePieces
public import ANNS.ChapterIII.FiniteIdentification
public import ANNS.ChapterIII.NormalCurveSource

/-! # Descending a triangulation along a proper modification of curves

No regularity of the exceptional fibers is assumed. Their union is a
closed analytic set with dense complement upstairs, hence finite.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open Integration Dimension Modification

namespace CurveTriangulation

variable {T : LocRingSpC} {π : T ⟶ R} [CompactSpace R.space]

theorem compact_domain (h : Over π A) : CompactSpace T.space := by
  refine ⟨?_⟩
  simpa only [preimage_univ] using h.proper.isCompact_preimage (isCompact_univ (X := R.space))

theorem finite_exceptional (h : Over π A) (ht : IsComplexManifold T)
    (ht' : ∀ p, localDim T p ≤ 1) : (π.val.base ⁻¹' A).Finite := by
  let := compact_domain h
  have he : interior (π.val.base ⁻¹' A) = ∅ := by
    simpa only [preimage_compl,compl_compl] using h.dense.interior_compl
  have hf := (smooth_small ht ht').2 _ (analytic_preimage h.analytic π)
  exact hf.subset fun x hx => ⟨subset_closure hx,by rw [he]; exact notMem_empty _⟩

theorem via_modification (h : Over π A) (ht : IsComplexManifold T)
    (ht' : ∀ p, localDim T p ≤ 1) :
    Triangulable R.space ∧ ∀ B, AnalyticSubset R B → (frontier B).Finite := by
  let := compact_domain h
  let := h.target.hausdorff
  let := ht.hausdorff
  obtain ⟨htri,hf⟩ := smooth_small ht ht'
  refine ⟨finite_identification htri h.proper.continuous
    h.onto (finite_exceptional h ht ht') ?_,?_⟩
  · intro x y e hn
    by_contra hx
    exact hn (h.away.injective hx e)
  · intro B hb
    exact finite_frontier_of_preimage (Y := R.space) (X := T.space) h.proper.continuous h.onto (analytic_closed hb)
      (hf _ (analytic_preimage hb π))

theorem reduced (h : IsComplexSpace R) (hr : ComplexGeometry.Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) :
    Triangulable R.space ∧ ∀ B, AnalyticSubset R B → (frontier B).Finite := by
  have ht := CurveNormalization.normalization_smooth h hr hd
  have hm := CurveNormalization.modification h hr
  refine via_modification hm ht ?_
  intro z
  obtain ⟨y,hy,he⟩ := hits_component hm ht z
  rw [manifold_component ht hy,dimension_off hm he]
  exact hd _

end CurveTriangulation
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
