module

public import ANNS.ChapterI.GreeneChartGreen
public import ANNS.ChapterI.RegularScalarCurrents

/-! # Uniqueness of a density tested on an open subset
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


variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsLocallyFiniteMeasure μ]

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] in
theorem Test.integrable_mul (h : Test n U g) (ho : IsOpen U)
    (hf : ContinuousOn f U) : Integrable (fun p ↦ f p * g p) μ := by
  have he : Continuous (fun p ↦ f p * g p) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · exact (hf.continuousAt (ho.mem_nhds hp)).mul h.smooth.continuous.continuousAt
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show p ∉ tsupport g from fun e ↦ hp (h.support e))] with q hq
      simp [hq]
  exact he.integrable_of_hasCompactSupport h.compact.mul_left

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] [IsLocallyFiniteMeasure μ] [BorelSpace M] in
theorem eq_of_ae [μ.IsOpenPosMeasure] (ho : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (ha : ∀ᵐ x ∂μ,x ∈ U → f x = g x) : EqOn f g U := by
  intro x hx
  by_contra hn
  have hv : (f-g) x ≠ 0 := sub_ne_zero.mpr hn
  have hw : U ∩ {p | (f-g) p ≠ 0} ∈ 𝓝 x :=
    inter_mem (ho.mem_nhds hx) (((hf.sub hg).continuousAt (ho.mem_nhds hx)).eventually_ne hv)
  obtain ⟨V,hv,hvo,hx'⟩ := mem_nhds_iff.mp hw
  apply (hvo.measure_pos μ ⟨x,hx'⟩).ne'
  have hh : ∀ᵐ p ∂μ,p ∉ V := by
    filter_upwards [ha] with y hy
    exact fun h ↦ (hv h).2 (sub_eq_zero.mpr (hy (hv h).1))
  simpa using ae_iff.mp hh

variable [SigmaCompactSpace M] [T2Space M]

theorem eq_of_tests [μ.IsOpenPosMeasure] (ho : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ b,Test n U b → (∫ p,f p * b p ∂μ) = ∫ p,g p * b p ∂μ) :
    EqOn f g U := by
  apply eq_of_ae (μ := μ) ho hf hg
  have hh : ∀ᵐ p ∂μ,p ∈ U → (f-g) p = 0 := by
    apply ho.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,Chart n)
      ((hf.sub hg).locallyIntegrableOn ho.measurableSet)
    intro b hb hc hs
    have ht : Test n U b := ⟨hb,hc,hs⟩
    simp_rw [smul_eq_mul,mul_comm (b _),Pi.sub_apply,sub_mul]
    rw [integral_sub (ht.integrable_mul ho hf) (ht.integrable_mul ho hg),he b ht,sub_self]
  filter_upwards [hh] with p hp h
  exact sub_eq_zero.mp (hp h)


end Beltrami

end ANNS.GreeneWu
