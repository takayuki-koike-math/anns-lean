module

public import ANNS.ChapterI.SobolevMetricEnergy
public import ANNS.ChapterI.HermitianCoordinatePairing

/-! # The actual integral Hermitian inner product on smooth sections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical ComplexConjugate

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def sobolevMetricInnerIntegrand (f h : C.compatible) (i : P.Index) (y : Fin n → ℝ) : ℂ :=
  (ρ.density (P.chart i) y : ℂ) * (g.form ((C.chart (P.chart i)).symm y)).inner
    ((C.trivialization (P.chart i)).symmₗ ℂ ((C.chart (P.chart i)).symm y) (C.sobolevVector P f i y))
    ((C.trivialization (P.chart i)).symmₗ ℂ ((C.chart (P.chart i)).symm y) (C.sobolevVector P h i y))

theorem sobolevMetricInnerIntegrand_continuousOn (f h : C.compatible) (i : P.Index) :
    ContinuousOn (C.sobolevMetricInnerIntegrand P g ρ f h i) (C.chart (P.chart i)).target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp (ρ.continuous (P.chart i)))).mul
    ((g.coordinateInner_continuous (C.trivialization (P.chart i))).comp
      ((C.chartBase_continuous (P.chart i)).prodMk
        (((C.sobolevVector_continuous P f i).comp continuous_subtypeVal).prodMk
          ((C.sobolevVector_continuous P h i).comp continuous_subtypeVal))))

theorem sobolevMetricInnerIntegrand_integrable (f h : C.compatible) (i : P.Index) :
    IntegrableOn (C.sobolevMetricInnerIntegrand P g ρ f h i) (C.sobolevCarrier P i) :=
  ((C.sobolevMetricInnerIntegrand_continuousOn P g ρ f h i).mono
    (C.sobolevCarrier_subset P i)).integrableOn_compact (C.sobolevCarrier_compact P i)

theorem sobolevMetricInnerIntegrand_re (f : C.compatible) (i : P.Index) (y : Fin n → ℝ) :
    (C.sobolevMetricInnerIntegrand P g ρ f f i y).re=C.sobolevMetricIntegrand P g ρ f i y := by
  simp only [sobolevMetricInnerIntegrand,sobolevMetricIntegrand,g.metricNorm_sq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem sobolevVector_add (f h : C.compatible) (i : P.Index) (y : Fin n → ℝ) :
    C.sobolevVector P (f+h) i y=C.sobolevVector P f i y+C.sobolevVector P h i y := by
  funext a
  exact congrArg (fun z : SmoothFields.compactSubmodule (Fin n → ℝ) ↦ z.val.val y)
    ((C.sobolevCoordinateLM P i a).map_add f h)

theorem sobolevVector_smul (c : ℂ) (f : C.compatible) (i : P.Index) (y : Fin n → ℝ) :
    C.sobolevVector P (c • f) i y=c • C.sobolevVector P f i y := by
  funext a
  exact congrArg (fun z : SmoothFields.compactSubmodule (Fin n → ℝ) ↦ z.val.val y)
    ((C.sobolevCoordinateLM P i a).map_smul c f)

def sobolevMetricInner (f h : C.compatible) : ℂ :=
  ∑ i : P.Index,∫ y in C.sobolevCarrier P i,C.sobolevMetricInnerIntegrand P g ρ f h i y

theorem sobolevMetricInner_re (f : C.compatible) :
    (C.sobolevMetricInner P g ρ f f).re=C.sobolevMetricEnergy P g ρ f := by
  change Complex.reCLM (∑ i : P.Index,∫ y in C.sobolevCarrier P i,
    C.sobolevMetricInnerIntegrand P g ρ f f i y)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ y in C.sobolevCarrier P i,C.sobolevMetricInnerIntegrand P g ρ f f i y).re=_
  calc
    _ = ∫ y in C.sobolevCarrier P i,RCLike.re (C.sobolevMetricInnerIntegrand P g ρ f f i y) :=
      (integral_re (C.sobolevMetricInnerIntegrand_integrable P g ρ f f i)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (C.sobolevMetricInnerIntegrand_re P g ρ f i))

theorem sobolevMetricInner_conj (f h : C.compatible) :
    conj (C.sobolevMetricInner P g ρ h f)=C.sobolevMetricInner P g ρ f h := by
  rw [sobolevMetricInner,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ by
    simp only [sobolevMetricInnerIntegrand,map_mul,Complex.conj_ofReal,(g.form _).conj_inner_symm])

theorem sobolevMetricInner_add (f h s : C.compatible) :
    C.sobolevMetricInner P g ρ (f+h) s=C.sobolevMetricInner P g ρ f s+C.sobolevMetricInner P g ρ h s := by
  have hp : ∀ i,C.sobolevMetricInnerIntegrand P g ρ (f+h) s i=
      C.sobolevMetricInnerIntegrand P g ρ f s i+C.sobolevMetricInnerIntegrand P g ρ h s i := by
    intro i
    funext y
    simp only [sobolevMetricInnerIntegrand,C.sobolevVector_add P,map_add,(g.form _).add_left,mul_add,Pi.add_apply]
  simp only [sobolevMetricInner,hp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_add
    (C.sobolevMetricInnerIntegrand_integrable P g ρ f s i)
    (C.sobolevMetricInnerIntegrand_integrable P g ρ h s i))

theorem sobolevMetricInner_smul (c : ℂ) (f h : C.compatible) :
    C.sobolevMetricInner P g ρ (c • f) h=conj c*C.sobolevMetricInner P g ρ f h := by
  have hp : ∀ i,C.sobolevMetricInnerIntegrand P g ρ (c • f) h i=
      fun y ↦ conj c*C.sobolevMetricInnerIntegrand P g ρ f h i y := by
    intro i
    funext y
    simp only [sobolevMetricInnerIntegrand,C.sobolevVector_smul P,map_smul,(g.form _).smul_left]
    ring
  simp only [sobolevMetricInner,hp,integral_const_mul,Finset.mul_sum]

theorem sobolevMetricInner_definite (f : C.compatible) (hf : C.sobolevMetricInner P g ρ f f=0) : f=0 := by
  have hE : C.sobolevMetricEnergy P g ρ f=0 := by
    rw [← C.sobolevMetricInner_re P g ρ f,hf,Complex.zero_re]
  obtain ⟨c,d,hc,hd,hb⟩ := C.sobolevMetricEnergy_comparison P g ρ
  have hn := (hb f).2
  rw [hE,mul_zero] at hn
  have hnorm : ‖C.sobolevInclusion P 0 f‖=0 := by nlinarith [sq_nonneg ‖C.sobolevInclusion P 0 f‖]
  apply C.sobolevInclusion_injective P 0
  simpa only [map_zero] using norm_eq_zero.mp hnorm

end ANNS.SmoothBundle.CoordinateCover
