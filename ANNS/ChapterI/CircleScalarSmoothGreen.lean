module

public import ANNS.ChapterI.CircleScalarGreen

/-! # Smooth Green solutions and the smooth Fredholm decomposition

The adjoint-kernel residual is smooth even for L² data. For smooth data the
Green solution is smooth. The actual smooth function splits orthogonally
into the formal-adjoint kernel and the image of the differential operator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical InnerProductSpace

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (m : ℕ) (a : Fin (m+2) → smoothCircle) (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

theorem circleScalarResidual_smooth (u : CircleL2) :
    ∃ k : smoothCircle,smoothL2 k=circleScalarResidual m a ha u ∧ scalarFormalAdjointTest (m+1) a k=0 := by
  have hk := circleScalarResidual_adjoint_kernel m a ha u
  obtain ⟨w,hw,h0⟩ := LinearPMap.mem_ker_iff.mp hk
  have hg : (circleScalarResidual m a ha u,smoothL2 0) ∈ (circleScalarOperator (m+1) a).adjoint.graph := by
    rw [map_zero,hw,← h0]
    exact (circleScalarOperator (m+1) a).adjoint.mem_graph w
  exact circleScalarOperator_adjoint_regular m a ha _ 0 hg

theorem circleScalarGreen_smooth (f : smoothCircle) :
    ∃ g : smoothCircle,smoothL2 g=circleScalarGreen m a ha (smoothL2 f) := by
  obtain ⟨k,hk,_⟩ := circleScalarResidual_smooth m a ha (smoothL2 f)
  have h := circleScalarGreen_solution m a ha (smoothL2 f)
  rw [← hk,← map_sub] at h
  obtain ⟨g,hg,_⟩ := weakScalar_regular m a ha _ (f-k)
    ((weakScalar_iff_graph (m+1) a ha _ _).mpr h)
  exact ⟨g,hg⟩

theorem circleScalar_smooth_decomposition (f : smoothCircle) :
    ∃ k g : smoothCircle,scalarFormalAdjointTest (m+1) a k=0 ∧
      k+smoothOperator (m+1) a g=f ∧
      inner ℂ (smoothL2 k) (smoothL2 (smoothOperator (m+1) a g))=0 ∧
      smoothL2 g=circleScalarGreen m a ha (smoothL2 f) := by
  obtain ⟨k,hk,hk0⟩ := circleScalarResidual_smooth m a ha (smoothL2 f)
  have h := circleScalarGreen_solution m a ha (smoothL2 f)
  rw [← hk,← map_sub] at h
  obtain ⟨g,hg,hAg⟩ := weakScalar_regular m a ha _ (f-k)
    ((weakScalar_iff_graph (m+1) a ha _ _).mpr h)
  refine ⟨k,g,hk0,?_,?_,hg⟩
  · rw [hAg]; abel
  · rw [← scalarFormalAdjoint_pairing,hk0,map_zero,inner_zero_left]

include ha in
theorem circleScalar_smooth_selfAdjoint_decomposition
    (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest (m+1) a f=smoothOperator (m+1) a f)
    (f : smoothCircle) :
    ∃ k g : smoothCircle,smoothOperator (m+1) a k=0 ∧
      k+smoothOperator (m+1) a g=f ∧
      inner ℂ (smoothL2 k) (smoothL2 (smoothOperator (m+1) a g))=0 := by
  obtain ⟨k,g,hk,hfg,hi,_⟩ := circleScalar_smooth_decomposition m a ha f
  exact ⟨k,g,(hformal k).symm.trans hk,hfg,hi⟩

include ha in
theorem smoothOperator_range_iff_circleScalarRange (f : smoothCircle) :
    f ∈ (smoothOperator (m+1) a).range ↔ smoothL2 f ∈ (circleScalarOperator (m+1) a).toFun.range := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨u,_,hu⟩ := (LinearPMap.mem_graph_iff _).mp (circleScalarOperator_smooth_graph (m+1) a g)
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    have h := (circleScalarOperator (m+1) a).mem_graph u
    change (u.val,(circleScalarOperator (m+1) a).toFun u) ∈ _ at h
    rw [hu] at h
    obtain ⟨g,_,hgf⟩ := weakScalar_regular m a ha u.val f
      ((weakScalar_iff_graph (m+1) a ha _ _).mpr h)
    exact ⟨g,hgf⟩

end ANNS.CircleSobolev
