module

public import ANNS.ChapterI.GreeneHarmonicGerm

/-! # A local smooth harmonic representative relative to Riemannian volume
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


variable {L : Functional M}

omit [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem chart_test_pair (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f ((chartAt (Chart n) a).source ∩ U))
    (hb : Test n U g) (hs : tsupport g ⊆ (chartAt (Chart n) a).source) :
    (∫ p,f p * g p ∂μ) = ∫ y,(f ∘ (chartAt (Chart n) a).symm) y *
      ((chartOp n a).ρ y * transport (chartAt (Chart n) a).symm g y) := by
  have hs' := subset_inter hs hb.support
  have hh : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (f*g) :=
    smooth_of_support ((chartAt (Chart n) a).open_source.inter ho) (hf.mul hb.smooth.contMDiffOn)
      (tsupport_mul_subset_right.trans hs')
  refine chart_integral hμ a hh.continuous (tsupport_mul_subset_right.trans hs) ?_ ?_
  · intro y hy
    rw [transport_apply (e := (chartAt (Chart n) a).symm) hy,Pi.mul_apply,comp_apply,mul_left_comm]
  · intro y hy
    simp [transport_outside (G := g) (e := (chartAt (Chart n) a).symm) hy]

theorem Weak.represent_chart (hμ : IsRiemannianVolume n μ) (hw : Weak n U L)
    (hb : Bounded n U L) (ho : IsOpen U) (a : M) :
    ∃ f : M → ℝ,Harmonic n ((chartAt (Chart n) a).source ∩ U) f ∧
      ∀ g,Test n ((chartAt (Chart n) a).source ∩ U) g → L g = ∫ p,f p * g p ∂μ := by
  obtain ⟨u,hu,hz,he⟩ := hw.chart_solution hb ho a
  have hf := harmonic_from_chart ho hu hz
  refine ⟨_,hf,fun g hg ↦ ?_⟩
  have hs := hg.support.trans inter_subset_left
  have hg' := hg.mono inter_subset_right
  obtain ⟨hG,hc,ht⟩ := hg'.pull hs
  let G := transport (chartAt (Chart n) a).symm g
  have ht' : tsupport G ⊆ (chartAt (Chart n) a).target := ht.trans inter_subset_left
  have hh : tsupport (fun y ↦ (chartOp n a).ρ y * G y) ⊆ tsupport G :=
    tsupport_mul_subset_right
  have hd := real_smooth_global (chartAt (Chart n) a).open_target
    ((good n a).density.mul hG.contDiffOn) (hh.trans ht')
  have h := he _ hd hc.mul_left (hh.trans ht)
  rw [density_cancel _ _ _ (good n a).positive,
    show transport (chartAt (Chart n) a) G = g from transport_id (e := (chartAt (Chart n) a).symm) hs] at h
  rw [chart_test_pair hμ ho hf.1 hg' hs,h]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ (chartAt (Chart n) a).target
  · simp [(chartAt (Chart n) a).right_inv hy]
  · simp [transport_outside (e := (chartAt (Chart n) a).symm) hy]


end Beltrami

end ANNS.GreeneWu
