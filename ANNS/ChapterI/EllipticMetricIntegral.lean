module

public import ANNS.ChapterI.EllipticPartitionIntegral
public import ANNS.ChapterI.EllipticMetricSymmetry
public import ANNS.ChapterI.SmoothBundleSections

/-! # Identification of the Hilbert metric with integration of the actual Hermitian pairing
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

open scoped ComplexConjugate Bundle

def pointPair (s f : C.compatible) (p : M) := (g.form p).inner (C.glue s p) (C.glue f p)

theorem metricIntegrand_factor (i : P.Index) (s f : C.compatible)
    {y : Chart n} (hy : y ∈ (C.chart (P.chart i)).target) :
    C.sobolevMetricInnerIntegrand P g ρ s f i y =
      C.volumeFactor P ρ i y • C.pointPair g s f ((C.chart (P.chart i)).symm y) := by
  rw [sobolevMetricInnerIntegrand,C.sobolevVector_fiber P s i hy,C.sobolevVector_fiber P f i hy,
    (g.form _).smul_left,Complex.conj_ofReal]
  let p := (C.chart (P.chart i)).symm y
  have hs (u v : B p) (t : ℝ) : (g.form p).inner u ((t:ℂ) • v) = (t:ℂ) * (g.form p).inner u v := by
    rw [← (g.form p).conj_inner_symm,(g.form p).smul_left,map_mul,
      starRingEnd_self_apply,(g.form p).conj_inner_symm]
  rw [hs,Complex.real_smul,volumeFactor,pointPair,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem pointPair_continuous (s f : C.compatible) :
    Continuous (C.pointPair g s f) := by
  have hc : Continuous (fun p ↦
      (⟨p,C.glue s p,C.glue f p⟩ : TotalSpace ((Fin r → ℂ) × (Fin r → ℂ)) (B ×ᵇ B))) := by
    apply (FiberBundle.Prod.isInducing_diag (Fin r → ℂ) B (Fin r → ℂ) B).continuous_iff.mpr
    exact (C.glue_contMDiff s).continuous.prodMk (C.glue_contMDiff f).continuous
  exact g.continuous_form.comp hc

theorem metricInner_integral [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (s f : C.compatible) :
    C.sobolevMetricInner P g ρ s f =
      ∫ p,C.pointPair g s f p ∂C.partitionVolume P ρ := by
  rw [C.partitionVolume_integral P ρ (C.pointPair_continuous g s f),sobolevMetricInner]
  apply Finset.sum_congr rfl
  intro i _
  exact setIntegral_congr_fun (C.sobolevCarrier_compact P i).measurableSet fun _ hy ↦
    C.metricIntegrand_factor P g ρ i s f (C.sobolevCarrier_subset P i hy)

end ANNS.SmoothBundle.CoordinateCover
