module

public import ANNS.ChapterI.GreeneMetricLocal

/-! # Green identity for a Riemannian measure on any one chart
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
variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    {μ : Measure M}


theorem chart_integral (hμ : IsRiemannianVolume n μ) (a : M)
    (hf : Continuous f) (hs : tsupport f ⊆ (chartAt (Chart n) a).source)
    {G : Chart n → ℝ} (he : ∀ y ∈ (chartAt (Chart n) a).target,(chartOp n a).ρ y * f ((chartAt (Chart n) a).symm y) = G y)
    (hz : ∀ y ∉ (chartAt (Chart n) a).target,G y = 0) :
    (∫ p,f p ∂μ) = ∫ y,G y := by
  have hx : ∀ p ∉ (chartAt (Chart n) a).source,f p = 0 :=
    fun _ hp ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hs h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx,
    hμ.chart_integral (chart_mem_maximalAtlas a) hf.continuousOn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_congr_fun (chartAt (Chart n) a).open_target.measurableSet (fun _ hy ↦ he _ hy)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem chart_green (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (hg : Test n U g) (hs : tsupport g ⊆ (chartAt (Chart n) a).source) :
    (∫ p,chartLap n a f p * g p ∂μ) = ∫ p,energy n f g p ∂μ := by
  let G := transport (chartAt (Chart n) a).symm g
  have hso := (chartAt (Chart n) a).open_source.inter ho
  have hsg : tsupport g ⊆ (chartAt (Chart n) a).source ∩ U := subset_inter hs hg.support
  have hb : tsupport (fun p ↦ chartLap n a f p * g p) ⊆ (chartAt (Chart n) a).source ∩ U :=
    tsupport_mul_subset_right.trans hsg
  have hu := smooth_of_support hso ((chartLap_smooth ho hf a).mul hg.smooth.contMDiffOn) hb
  have hv := smooth_of_support ho (energy_smooth ho hf hg.smooth.contMDiffOn)
    ((energy_support f g).trans hg.support)
  obtain ⟨hd,hc,ht⟩ := hg.pull hs
  have ht' : tsupport G ⊆ (chartAt (Chart n) a).target := ht.trans inter_subset_left
  have he := ((good n a).mono (inter_subset_left (t := (chartAt (Chart n) a).symm ⁻¹' U))).real_green
    (open_window ho a) (chart_smooth hf a) hd hc ht
  refine Eq.trans (chart_integral hμ a hu.continuous (hb.trans inter_subset_left) ?_ ?_)
    (he.trans (chart_integral hμ a hv.continuous ((energy_support f g).trans hs) ?_ ?_).symm)
  · intro y hy
    rw [Pi.mul_apply,chartLap_apply hy,transport_apply (e := (chartAt (Chart n) a).symm) hy,Divergence.weighted,mul_assoc]
  · intro y hy
    rw [transport_outside (e := (chartAt (Chart n) a).symm) hy,mul_zero]
  · intro y hy
    by_cases hx : (chartAt (Chart n) a).symm y ∈ U
    · rw [energy_chart hy ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
        (hg.smooth.mdifferentiable (by simp) _)]
      have eq (i) := (rd_congr (transport_germ (G := g) (e := (chartAt (Chart n) a).symm) hy) i).eq_of_nhds
      simp only [Divergence.energy,eq]
    · have hz : y ∉ tsupport G := fun h ↦ hx (ht h).2
      have hh : (chartAt (Chart n) a).symm y ∉ tsupport (energy n f g) :=
        fun h ↦ hx (hg.support (energy_support f g h))
      unfold G at hz
      simp [image_eq_zero_of_notMem_tsupport hh,Divergence.energy,fun i ↦ Divergence.rd_off i hz]
  · intro y hy
    have h : y ∉ tsupport (transport (chartAt (Chart n) a).symm g) := fun e ↦ hy (ht' e)
    simp [Divergence.energy,fun i ↦ Divergence.rd_off i h]


end Beltrami

end ANNS.GreeneWu
