module

public import ANNS.ChapterI.SmoothSliceCharts
public import ANNS.ChapterI.SmoothLinearChartChange

/-! # Mini-Exercise I.8.1(ii). The actual embedded inclusion of the slice -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E M F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Set M}

variable [IsManifold 𝓘(ℝ,E) ∞ M] (A : Atlas E F K S)

namespace Atlas

theorem isSmoothEmbedding : letI := A.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val : S → M) := by
  let := A.chartedSpace
  let := A.isManifold
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := F) ?_,IsEmbedding.subtypeVal⟩
  intro p
  let B := (A.box p).transHomeomorph (A.model p).toHomeomorph
  have hB : B ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
    obtain ⟨h₁,h₂⟩ := linear_chart (A.smooth p) (A.inverse p) (A.model p)
    exact B.mem_maximalAtlas_of_contMDiffOn h₁ h₂
  have hA : A.chart p ∈ IsManifold.maximalAtlas 𝓘(ℝ,K) ∞ S :=
    IsManifold.subset_maximalAtlas ⟨p,rfl⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodComm ℝ K F).trans (A.model p))
    (A.chart p) B (A.mem p) (A.mem p) hA hB (fun _ h ↦ h) ?_
  intro v hv
  have ht : v ∈ (A.chart p).target := by simpa only [mfld_simps] using hv
  change A.model p (A.box p (A.param p v).val)=A.model p (0,v)
  change ((0 : F),v) ∈ (A.box p).target at ht
  rw [A.param_val p ht,(A.box p).right_inv ht]

include A in
theorem embedded :
    ∃ (_ : ChartedSpace K S), IsManifold 𝓘(ℝ,K) ∞ S ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val : S → M) :=
  ⟨A.chartedSpace,A.isManifold,A.isSmoothEmbedding⟩

end Atlas

end ANNS.SmoothSlices
