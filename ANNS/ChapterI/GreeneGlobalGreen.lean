module

public import ANNS.ChapterI.GreeneLapCalculus
public import ANNS.ChapterI.GreeneTestLocalization

/-! # Global Green identity and symmetry on compact tests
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


omit [T2Space M] in
theorem Test.energy_int (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (hg : Test n U g) :
    Integrable (energy n f g) μ := by
  let := hμ.locallyFinite
  have ht := energy_support (n := n) f g
  exact (smooth_of_support ho (energy_smooth ho hf hg.smooth.contMDiffOn)
    (ht.trans hg.support)).continuous.integrable_of_hasCompactSupport
      (hg.compact.of_isClosed_subset (isClosed_tsupport _) ht)

theorem green (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (hg : Test n U g) :
    (∫ p,lap n f p * g p ∂μ) = ∫ p,energy n f g p ∂μ := by
  let := hμ.locallyFinite
  apply localize (n := n) (U := U) (fun b ↦ (∫ p,lap n f p * b p ∂μ) =
    ∫ p,energy n f b p ∂μ) ?_ ?_ ?_ hg
  · have hz : energy n f 0 = 0 := by
      funext x
      change mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) (fun _ : M ↦ 0) x (gradient n f x) = 0
      rw [mfderiv_const]
      rfl
    simp [hz]
  · intro u v hu hv h1 h2
    have he : energy n f (u+v) = fun p ↦ energy n f u p + energy n f v p := by
      funext p
      unfold energy
      rw [mfderiv_add (hu.smooth.mdifferentiable (by simp) p)
        (hv.smooth.mdifferentiable (by simp) p)]
      rfl
    have hc := (lap_smooth ho hf).continuousOn
    simp_rw [Pi.add_apply,mul_add,he]
    rw [integral_add (hu.integrable_mul ho hc) (hv.integrable_mul ho hc),
      integral_add (hu.energy_int hμ ho hf) (hv.energy_int hμ ho hf),h1,h2]
  · intro p _
    refine ⟨(chartAt (Chart n) p).source,(chartAt (Chart n) p).open_source,mem_chart_source _ _,fun b hb hs ↦ ?_⟩
    rw [← chart_green hμ ho hf hb hs]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ tsupport b
    · rw [lap_eq ho hf (hs hq) (hb.support hq)]
    · simp [image_eq_zero_of_notMem_tsupport hq]

theorem swap (hμ : IsRiemannianVolume n μ) (hf : Test n univ f) (hg : Test n univ g) :
    (∫ p,lap n f p * g p ∂μ) = ∫ p,f p * lap n g p ∂μ := by
  rw [green hμ isOpen_univ hf.smooth.contMDiffOn hg]
  simp_rw [mul_comm (f _),energy_symm n f g]
  rw [green hμ isOpen_univ hg.smooth.contMDiffOn hf]


end Beltrami

end ANNS.GreeneWu
