module

public import ANNS.ChapterIII.SmoothCurvePieces
public import ANNS.ChapterIII.NormalCurveSource
public import ANNS.ChapterIII.DimensionReduction

/-! # Proper modifications and triangulations of possibly singular open curves

The modification is one-to-one off the inverse image of its exceptional
set. On a smooth curve this inverse image is closed discrete. This is
enough to descend triangulations marking any locally finite set.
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

variable {T : LocRingSpC} {π : T ⟶ R}

theorem sparse_exceptional (h : Over π A) (ht : IsComplexManifold T)
    (ht' : ∀ p, localDim T p ≤ 1) : Sparse (π.val.base ⁻¹' A) := by
  have he : interior (π.val.base ⁻¹' A) = ∅ := by
    simpa only [preimage_compl,compl_compl] using h.dense.interior_compl
  have hf := (smooth_fine ht ht').2 _ (analytic_preimage h.analytic π)
  exact hf.mono fun x hx => ⟨subset_closure hx,by rw [he]; exact notMem_empty _⟩

theorem marks_via_modification (h : Over π A) (ht : IsComplexManifold T)
    (ht' : ∀ p, localDim T p ≤ 1) :
    Marked R.space ∧ ∀ B, AnalyticSubset R B → Sparse (frontier B) := by
  let := h.target.hausdorff
  let := ht.hausdorff
  let := ht.countable
  let := remark_2_30 (example_2_31_i ht)
  let := remark_2_30 h.target
  obtain ⟨htri,hf⟩ := smooth_fine ht ht'
  refine ⟨htri.descend h.proper
    h.onto (sparse_exceptional h ht ht') ?_,?_⟩
  · intro x y e hn
    by_contra hx
    exact hn (h.away.injective hx e)
  · intro B hb
    exact sparse_frontier_of_preimage (Y := R.space) (X := T.space) h.proper h.onto (analytic_closed hb)
      (hf _ (analytic_preimage hb π))

theorem marks_reduced (h : IsComplexSpace R) (hr : ComplexGeometry.Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) :
    Marked R.space ∧ ∀ B, AnalyticSubset R B → Sparse (frontier B) := by
  have ht := CurveNormalization.normalization_smooth h hr hd
  have hm := CurveNormalization.modification h hr
  refine marks_via_modification hm ht ?_
  intro z
  obtain ⟨y,hy,he⟩ := hits_component hm ht z
  rw [manifold_component ht hy,dimension_off hm he]
  exact hd _

theorem marks (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) :
    Marked R.space ∧ ∀ B, AnalyticSubset R B → Sparse (frontier B) := by
  let e := Reduction.topology R
  obtain ⟨ht,hf⟩ := marks_reduced (Reduction.complex h) (Reduction.reduced R)
    (fun p => by rw [reduction_local]; exact hd _)
  exact ⟨ht.transport e,fun B hb =>
    sparse_frontier_of_preimage e.isProperMap e.surjective (analytic_closed hb)
      (hf _ (analytic_preimage hb (Reduction.inclusion R)))⟩

end CurveTriangulation
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
