module

public import ANNS.ChapterI.GreeneTestSeparation

/-! # The positive Laplace–Beltrami operator and independence of the chart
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
/-- Positive Laplacian. On the flat model this is minus the sum of pure second partials. -/
def lap (f : M → ℝ) (p : M) := chartLap n p f p

variable [SigmaCompactSpace M]

variable (n M) in
theorem volume_exists [MeasurableSpace M] [BorelSpace M] :
    ∃ μ : Measure M,IsRiemannianVolume n μ := by
  obtain ⟨A⟩ := SmoothBundle.nonempty_adaptedCenters (E := Chart n)
    (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  exact A.bundleCoordinateCover.globalVolume_exists

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [T2Space M] [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem overlap (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (a b : M) :
    EqOn (chartLap n a f) (chartLap n b f) (((chartAt (Chart n) a).source ∩ (chartAt (Chart n) b).source) ∩ U) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := volume_exists n M
  let := hμ.locallyFinite
  let := hμ.openPos
  apply eq_of_tests (μ := μ) (n := n) (((chartAt (Chart n) a).open_source.inter (chartAt (Chart n) b).open_source).inter ho)
    ((chartLap_smooth ho hf a).continuousOn.mono fun _ hp ↦ ⟨hp.1.1,hp.2⟩)
    ((chartLap_smooth ho hf b).continuousOn.mono fun _ hp ↦ ⟨hp.1.2,hp.2⟩)
  intro g hg
  have hg' := hg.mono inter_subset_right
  exact (chart_green hμ ho hf hg' (a := a) fun _ hp ↦ (hg.support hp).1.1).trans
    (chart_green hμ ho hf hg' (a := b) fun _ hp ↦ (hg.support hp).1.2).symm

theorem lap_eq (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U)
    (ha : p ∈ (chartAt (Chart n) a).source) (hp : p ∈ U) : lap n f p = chartLap n a f p :=
  overlap ho hf p a ⟨⟨mem_chart_source _ _,ha⟩,hp⟩

theorem lap_chart (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U)
    (hy : y ∈ window n a U) :
    lap n f ((chartAt (Chart n) a).symm y) = (chartOp n a).delta (f ∘ (chartAt (Chart n) a).symm) y :=
  (lap_eq ho hf ((chartAt (Chart n) a).map_target hy.1) hy.2).trans (chartLap_apply hy.1)

theorem lap_smooth (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) :
    ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (lap n f) U := by
  intro p hp
  have h : p ∈ (chartAt (Chart n) p).source ∩ U := ⟨mem_chart_source _ _,hp⟩
  have he := (chartLap_smooth ho hf p).congr (f₁ := lap n f)
    (fun _ hy ↦ lap_eq ho hf hy.1 hy.2)
  exact (he.contMDiffAt (((chartAt (Chart n) p).open_source.inter ho).mem_nhds h)).contMDiffWithinAt


end Beltrami

end ANNS.GreeneWu
