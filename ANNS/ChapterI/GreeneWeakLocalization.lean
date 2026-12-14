module

public import ANNS.ChapterI.GreeneMetricWeak

/-! # Weak harmonicity commutes with the density correction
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


variable {L : Functional M} {F : Chart n → ℝ}

omit [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
  [T2Space M] [SigmaCompactSpace M] in
theorem density_cancel (L : Functional M) (a : M) (F : Chart n → ℝ)
    (hp : ∀ y ∈ (chartAt (Chart n) a).target,0 < (chartOp n a).ρ y) :
    inCoordinates n a L (fun y ↦ (chartOp n a).ρ y * F y) = L (transport (chartAt (Chart n) a) F) := by
  rw [inCoordinates_apply]
  apply congrArg
  funext p
  by_cases hy : p ∈ (chartAt (Chart n) a).source
  · rw [transport_apply hy,transport_apply hy,inv_mul_cancel_left₀ (hp _ ((chartAt (Chart n) a).map_source hy)).ne']
  · rw [transport_outside hy,transport_outside hy]

theorem lap_transport (hf : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ (chartAt (Chart n) a).target) :
    lap n (transport (chartAt (Chart n) a) F) = transport (chartAt (Chart n) a) ((chartOp n a).delta F) := by
  have ht : Test n univ (transport (chartAt (Chart n) a) F) :=
    push hf.contDiffOn hc (fun y hy ↦ ⟨hs hy,mem_univ _⟩)
  funext p
  by_cases hp : p ∈ (chartAt (Chart n) a).source
  · rw [lap_eq isOpen_univ ht.smooth.contMDiffOn hp (mem_univ _),transport_apply hp,chartLap]
    apply Divergence.delta_congr
    filter_upwards [(chartAt (Chart n) a).open_target.mem_nhds ((chartAt (Chart n) a).map_source hp)] with y hy
    rw [comp_apply,transport_apply ((chartAt (Chart n) a).map_target hy),(chartAt (Chart n) a).right_inv hy]
  · have hz := (lap_support n _).trans (transport_compact (e := chartAt (Chart n) a) hc hs).2
    rw [transport_outside hp,image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hz h))]

theorem Weak.localize (hw : Weak n U L) (a : M) :
    (chartOp n a).WeakPoisson (window n a U) (inCoordinates n a L) 0 := by
  intro b hb hc hs
  rw [density_cancel _ _ _ (good n a).positive,
    ← lap_transport hb hc (hs.trans inter_subset_left),
    hw _ (push hb.contDiffOn hc hs)]
  simp

theorem Weak.chart_solution (hw : Weak n U L) (hb : Bounded n U L)
    (ho : IsOpen U) (a : M) :
    ∃ u : Chart n → ℝ,ContDiffOn ℝ ∞ u (window n a U) ∧
      EqOn ((chartOp n a).delta u) 0 (window n a U) ∧
      ∀ b : Chart n → ℝ,ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ window n a U →
        inCoordinates n a L b = ∫ y,u y * b y :=
  (hw.localize a).regularity ((good n a).mono inter_subset_left) (open_window ho a)
    contDiffOn_const (hb.localize a)


end Beltrami

end ANNS.GreeneWu
