module

public import ANNS.ChapterI.GreeneLaplacian

/-! # Linearity, support and the energy term in the Laplacian of a square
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable (n) in
theorem lap_congr (he : f =ᶠ[𝓝 p] g) : lap n f p = lap n g p := by
  have hp : p ∈ (chartAt (Chart n) p).source := mem_chart_source _ _
  have ht : Tendsto (chartAt (Chart n) p).symm (𝓝 (chartAt (Chart n) p p)) (𝓝 p) := by
    simpa only [(chartAt (Chart n) p).left_inv hp] using ((chartAt (Chart n) p).continuousAt_symm ((chartAt (Chart n) p).map_source hp)).tendsto
  exact (chartOp n p).delta_congr (he.comp_tendsto ht)

variable (n) in
theorem lap_const (r : ℝ) : lap n (fun _ : M ↦ r) = 0 := by
  funext p
  change (chartOp n p).delta (fun _ ↦ r) (chartAt (Chart n) p p) = 0
  rw [Divergence.delta_const]
  rfl

variable (n) in
theorem lap_support (f : M → ℝ) : tsupport (lap n f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  apply hp
  have he : f =ᶠ[𝓝 p] (fun _ ↦ 0) := notMem_tsupport_iff_eventuallyEq.mp h
  rw [lap_congr n he,lap_const]
  rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem lap_add (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g) :
    lap n (f+g) = lap n f + lap n g := by
  funext p
  exact (good n p).delta_add (chartAt (Chart n) p).open_target (chart_smooth_on hf p)
    (chart_smooth_on hg p) ((chartAt (Chart n) p).map_source (mem_chart_source _ _))

theorem lap_smul (r : ℝ) (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) :
    lap n (r • f) = r • lap n f := by
  funext p
  exact (good n p).delta_scale (chartAt (Chart n) p).open_target (chart_smooth_on hf p) r
    ((chartAt (Chart n) p).map_source (mem_chart_source _ _))

theorem lap_square (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (p : M) :
    lap n (fun q ↦ f q ^ 2) p = 2 * f p * lap n f p - 2 * energy n f f p := by
  have hp : p ∈ (chartAt (Chart n) p).source := mem_chart_source _ _
  have hy := (chartAt (Chart n) p).map_source hp
  have he := (good n p).delta_sq (chartAt (Chart n) p).open_target (chart_smooth_on hf p) hy
  have h := energy_chart hy (hf.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  simp only [comp_apply,(chartAt (Chart n) p).left_inv hp] at he h
  rw [h]
  exact he

variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem smooth_lap (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (lap n f) :=
  contMDiffOn_univ.mp (lap_smooth isOpen_univ hf.contMDiffOn)

theorem Test.laplacian (hf : Test n U f) : Test n U (lap n f) :=
  ⟨smooth_lap hf.smooth,hf.compact.of_isClosed_subset (isClosed_tsupport _) (lap_support n f),
    (lap_support n f).trans hf.support⟩


end Beltrami

end ANNS.GreeneWu
