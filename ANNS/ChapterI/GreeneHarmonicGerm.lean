module

public import ANNS.ChapterI.GreeneWeakLocalization

/-! # Harmonic germs in coordinates and on the base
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
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


theorem Harmonic.coordinates (h : Harmonic n U f) (ho : IsOpen U) (a : M) :
    (equation n M).kernel.SolvesOn a (window n a U) (f ∘ (chartAt (Chart n) a).symm) := by
  refine (solves_iff (open_window ho a) inter_subset_left).mpr ⟨chart_smooth h.1 a,?_⟩
  intro y hy
  rw [← lap_chart ho h.1 hy]
  exact h.2 hy.2

theorem of_chart {V : Set (Chart n)} {u : Chart n → ℝ}
    (ho : IsOpen V) (hs : V ⊆ (chartAt (Chart n) a).target)
    (hu : ContDiffOn ℝ ∞ u V) (hz : EqOn ((chartOp n a).delta u) 0 V)
    (he : EqOn (f ∘ (chartAt (Chart n) a).symm) u V) : Harmonic n ((chartAt (Chart n) a).symm '' V) f := by
  have hv := (window_chart ho hs).1
  have hf := from_chart hs (hu.congr he)
  refine ⟨hf,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hh : y ∈ window n a ((chartAt (Chart n) a).symm '' V) := ⟨hs hy,mem_image_of_mem _ hy⟩
  rw [lap_chart hv hf hh,(chartOp n a).delta_congr (he.eventuallyEq_of_mem (ho.mem_nhds hy))]
  exact hz hy

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem image_window (a : M) (U : Set M) : (chartAt (Chart n) a).symm '' window n a U = (chartAt (Chart n) a).source ∩ U := by
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(chartAt (Chart n) a).map_target hy.1,hy.2⟩
  · intro hp
    exact ⟨chartAt (Chart n) a p,⟨(chartAt (Chart n) a).map_source hp.1,by rw [mem_preimage,(chartAt (Chart n) a).left_inv hp.1]; exact hp.2⟩,
      (chartAt (Chart n) a).left_inv hp.1⟩

theorem harmonic_from_chart {u : Chart n → ℝ}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u (window n a U))
    (hz : EqOn ((chartOp n a).delta u) 0 (window n a U)) :
    Harmonic n ((chartAt (Chart n) a).source ∩ U) (u ∘ chartAt (Chart n) a) := by
  rw [← image_window]
  apply of_chart (open_window ho a) inter_subset_left hu hz
  intro y hy
  simp [(chartAt (Chart n) a).right_inv hy.1]


end Beltrami

end ANNS.GreeneWu
