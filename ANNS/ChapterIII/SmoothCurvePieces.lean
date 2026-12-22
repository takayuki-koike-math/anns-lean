module

public import ANNS.ChapterIII.CurveFrontier
public import ANNS.ChapterIII.DiscreteIdentification
public import ANNS.ChapterIII.ComplexOpen
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # Smooth complex spaces of dimension at most one

The clopen one-dimensional part has a triangulation subordinate to any
neighborhood cover. The remaining points form a closed discrete set.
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

open Dimension
namespace CurveTriangulation

theorem smooth_fine (h : IsComplexManifold R) (hd : ∀ p, localDim R p ≤ 1) :
    Fine R.space ∧ ∀ B, AnalyticSubset R B → Sparse (frontier B) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 (example_2_31_i h)
  have ho := h.chart.dimension_locallyConstant.isClopen_fiber 1
  let U : Opens R.space := ⟨{x | h.chart.dimension x = 1},ho.isOpen⟩
  have ht : (h.chart.onOpen U).Pure 1 := fun x => x.property
  have hf : Sparse ((U : Set R.space)ᶜ) := by
    refine sparse_of_closed_discrete U.isOpen.isClosed_compl ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro p hp
    have he := smooth (h.chart.at_dimension p)
    have hn : h.chart.dimension p ≤ 1 := by exact_mod_cast he.ge.trans (hd p)
    have hx : h.chart.dimension p ≠ 1 := hp
    have hz : localDim R p = 0 := by
      rw [he,show h.chart.dimension p = 0 by omega,Nat.cast_zero]
    exact ⟨{p},(zero_iff_isolated (example_2_31_i h) p).mp hz,
      inter_eq_left.mpr (singleton_subset_iff.mpr hp)⟩
  let g : U → R.space := Subtype.val
  have hg : range g = U := Subtype.range_coe
  have hp : IsProperMap g := ho.isClosed.isClosedEmbedding_subtypeVal.isProperMap
  constructor
  · let := SmoothTriangulation.charted ht
    let := SmoothTriangulation.manifold ht
    intro V hv
    obtain ⟨ι,T,hT⟩ := riemann_subordinate (V := fun x : U => g ⁻¹' V (g x))
      (fun x => hp.continuous.continuousAt (hv (g x)))
    apply discrete_adjoin T hp Subtype.val_injective (hg.symm ▸ hf) hv
    intro s
    obtain ⟨x,hx⟩ := hT s
    exact ⟨g x,image_subset_iff.mpr hx⟩
  intro B hb
  have hu : IsOpenMap g := U.isOpen.isOpenMap_subtypeVal
  have hpre : Sparse (g ⁻¹' frontier B) := by
    rw [hu.preimage_frontier_eq_frontier_preimage continuous_subtypeVal]
    have hu' : (h.chart.onOpen U).AnalyticSubset (g ⁻¹' B) :=
      (atlas_iff _).mp (analytic_preimage hb (h.chart.includeOpen U))
    exact sparse_of_closed_discrete isClosed_frontier (SmoothTriangulation.discrete_frontier ht hu'
      ((analytic_closed hb).preimage continuous_subtypeVal))
  refine (hf.union (hpre.image hp)).mono ?_
  intro x hx
  by_cases he : x ∈ U
  · exact Or.inr ⟨⟨x,he⟩,hx,rfl⟩
  exact Or.inl he

end CurveTriangulation
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
