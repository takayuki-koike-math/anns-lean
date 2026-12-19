module

public import ANNS.ChapterIII.ChartTestExists
public import ANNS.ChapterIII.IntegrationClosed
public import ANNS.ChapterI.ManifoldSimplexCurrents

/-! # ANNS III.2.100. Commutation of chart extension by zero with the manifold exterior derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
set_option backward.defeqAttrib.useBackward true

namespace ANNS.ChapterIII.ChartTest

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldExteriorDerivative ChartScalarReconstruction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {k : ℕ}
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : E → E [⋀^Fin k]→L[ℝ] ℂ)


variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)


open ManifoldSimplexCurrents

include hc in
theorem testD_extend (he : ContDiff ℝ ∞ η)
    (ht : tsupport η ⊆ c.target) (hk : HasCompactSupport η)
    (f : (A.formCover (Fin k)).TestSpace K) (hf : scalarForm A f.val = extend c η) :
    scalarForm A (testDCLM A K f).val = extend c (extDeriv η) := by
  change scalarForm A (smoothD A f.val) = _
  funext x
  by_cases hx : x ∈ c.source
  · obtain ⟨j,hj⟩ := A.modelCover.covers x
    have h : coordinate c (scalarForm A f.val) =ᶠ[𝓝 (c x)] η := by
      rw [hf]
      filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
      exact extend_coord c hc η hy
    have hd : DifferentiableAt ℝ (coordinate c (scalarForm A f.val)) (c x) :=
      (he.differentiable (by simp) _).congr_of_eventuallyEq h
    rw [smoothD_scalarForm,d_eq_inChart A _ (coordinate_smooth A f.val) j hj,
      inChart_eq (A.chart j) c (A.modelCover.chart_smooth j) hc _ hj hx hd,inChart,h.extDeriv_eq,
      extend,ite_eq_left hx]
    rfl
  rw [extend_off c _ hx]
  let L := c.symm '' tsupport η
  have hL : IsClosed L := (hk.isCompact.image_of_continuousOn
    (c.continuousOn_symm.mono ht)).isClosed
  have hfL : f.val ∈ (A.formCover (Fin k)).supported L := by
    intro y hy
    apply (ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) y) (Fin k)).injective
    rw [map_zero]
    exact (congrFun hf y).trans (supported c η hy)
  have hx' : x ∉ L := by
    rintro ⟨y,hy,rfl⟩
    exact hx (c.map_target (ht hy))
  exact (congrArg (ScalarLineForms.scalarFormEquiv _ _)
    (smoothD_supported A hL f.val hfL x hx')).trans (map_zero _)

end ANNS.ChapterIII.ChartTest
