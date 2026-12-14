module

public import ANNS.ChapterI.SobolevRellichJets

/-! # Rellich compactness on compact manifolds with arbitrary complex bundles

The closed isometric realization of the completed jet space lets us take
the inverse image of a product of compact subsets of the chart L² spaces.
In particular no trivialization of the whole bundle enters the argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.CompactSobolev

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


theorem sobolevLower_compact {k l : ℕ} (h : k < l) :
    IsCompactOperator (C.sobolevLower P h.le) := by
  let W := Lp ℂ 2 (volume : Measure (Fin n → ℝ))
  let I := C.SobolevJetIndex P k
  let T := C.sobolevLower P h.le
  have hi (z : I) : ∃ K : Set W, IsCompact K ∧
      ∀ u ∈ Metric.ball (0 : C.SobolevSpace P l) 1,C.sobolevJetCoordinate P k z (T u) ∈ K := by
    obtain ⟨K,hK,ht⟩ := (isCompactOperator_iff_image_ball_subset_compact
      ((C.sobolevJetCoordinate P k z).comp T).toLinearMap zero_lt_one).mp
      (C.sobolevJetCoordinate_compact P h z)
    exact ⟨K,hK,fun u hu ↦ ht ⟨u,hu,rfl⟩⟩
  choose K hc ht using hi
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ W)
  have he := e.toHomeomorph.isClosedEmbedding.comp
    (C.sobolevCompletedJet P k).isometry.isClosedEmbedding
  apply (isCompactOperator_iff_image_ball_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨_,he.isCompact_preimage (isCompact_univ_pi hc),?_⟩
  rintro _ ⟨u,hu,rfl⟩ z _
  exact ht z u hu

theorem sobolevToL2_compact {k : ℕ} (hk : 0 < k) :
    IsCompactOperator (C.sobolevToL2 P k) :=
  C.sobolevLower_compact P hk

end ANNS.SmoothBundle.CoordinateCover
