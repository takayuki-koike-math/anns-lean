module

public import ANNS.ChapterIII.SmoothCurveTriangulation
public import ANNS.ChapterIII.FiniteComplement
public import ANNS.ChapterIII.ComplexOpen

/-! # Compact smooth spaces of dimension at most one

The one-dimensional part is clopen. Its complement is compact discrete.
This allows arbitrary additional isolated points, including spaces with
no one-dimensional component.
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

variable [CompactSpace R.space]

theorem smooth_small (h : IsComplexManifold R) (hd : ∀ p, localDim R p ≤ 1) :
    Triangulable R.space ∧ ∀ B, AnalyticSubset R B → (frontier B).Finite := by
  let := h.hausdorff
  have ho := h.chart.dimension_locallyConstant.isClopen_fiber 1
  let U : Opens R.space := ⟨{x | h.chart.dimension x = 1},ho.isOpen⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp ho.isClosed.isCompact
  have ht : (h.chart.onOpen U).Pure 1 := fun x => x.property
  have hf : ((U : Set R.space)ᶜ).Finite := by
    refine U.isOpen.isClosed_compl.isCompact.finite ?_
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
  refine ⟨finite_complement (SmoothTriangulation.triangulate ht)
    (show Continuous g from continuous_subtypeVal) Subtype.val_injective (hg.symm ▸ hf),?_⟩
  intro B hb
  have hu : IsOpenMap g := U.isOpen.isOpenMap_subtypeVal
  have hpre : (g ⁻¹' frontier B).Finite := by
    rw [hu.preimage_frontier_eq_frontier_preimage continuous_subtypeVal]
    have hu' : (h.chart.onOpen U).AnalyticSubset (g ⁻¹' B) :=
      (atlas_iff _).mp (analytic_preimage hb (h.chart.includeOpen U))
    exact isClosed_frontier.isCompact.finite (SmoothTriangulation.discrete_frontier ht hu'
      ((analytic_closed hb).preimage continuous_subtypeVal))
  refine (hf.union (hpre.image g)).subset ?_
  intro x hx
  by_cases he : x ∈ U
  · exact Or.inr ⟨⟨x,he⟩,hx,rfl⟩
  exact Or.inl he

end CurveTriangulation
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
