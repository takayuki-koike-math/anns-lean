module

public import ANNS.ChapterI.GreeneTestWindows

/-! # Local smoothness and support of the energy and chart Laplacian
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
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable (n) in
def chartLap (a : M) (f : M → ℝ) (p : M) : ℝ :=
  (chartOp n a).delta (f ∘ (chartAt (Chart n) a).symm) (chartAt (Chart n) a p)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem chartLap_apply (hy : y ∈ (chartAt (Chart n) a).target) :
    chartLap n a f ((chartAt (Chart n) a).symm y) = (chartOp n a).delta (f ∘ (chartAt (Chart n) a).symm) y := by
  unfold chartLap
  rw [(chartAt (Chart n) a).right_inv hy]

theorem chartLap_smooth (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (a : M) :
    ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (chartLap n a f) ((chartAt (Chart n) a).source ∩ U) := by
  have he := ((good n a).mono (inter_subset_left (t := (chartAt (Chart n) a).symm ⁻¹' U))).delta
    (open_window ho a) (chart_smooth hf a)
  apply (contMDiffOn_iff_contDiffOn.mpr he).comp
    ((contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas a)).mono inter_subset_left)
  intro p hp
  exact ⟨(chartAt (Chart n) a).map_source hp.1,by rw [mem_preimage,(chartAt (Chart n) a).left_inv hp.1]; exact hp.2⟩

theorem energy_smooth (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U)
    (hg : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ g U) : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (energy n f g) U := by
  intro p hp
  have he := ((good n p).mono (inter_subset_left (t := (chartAt (Chart n) p).symm ⁻¹' U))).energy
    (open_window ho p) (chart_smooth hf p) (chart_smooth hg p)
  have hm : ContDiffOn ℝ ∞ (energy n f g ∘ (chartAt (Chart n) p).symm) (window n p U) := by
    refine he.congr fun y hy ↦ energy_chart hy.1 ?_ ?_
    · exact (hf.contMDiffAt (ho.mem_nhds hy.2)).mdifferentiableAt (by simp)
    · exact (hg.contMDiffAt (ho.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have ha := from_chart inter_subset_left hm
  have hs := (window_chart (a := p) (open_window (n := n) ho p) inter_subset_left).1
  have hx : p ∈ (chartAt (Chart n) p).source := mem_chart_source _ _
  have hx' := (chartAt (Chart n) p).left_inv hx
  exact (ha.contMDiffAt (hs.mem_nhds
    ⟨chartAt (Chart n) p p,⟨(chartAt (Chart n) p).map_source hx,by rw [mem_preimage,hx']; exact hp⟩,hx'⟩)).contMDiffWithinAt

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem energy_support (f g : M → ℝ) : tsupport (energy n f g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  apply hp
  unfold energy
  change g =ᶠ[𝓝 p] (fun _ ↦ 0) at he
  rw [he.mfderiv_eq,mfderiv_const]
  simp


end Beltrami

end ANNS.GreeneWu
