module

public import ANNS.ChapterIII.KernelLimits
public import ANNS.ChapterIII.PshHessian

/-! # ANNS III.2.82. Interchange of a circular mean and the radial kernel for bounded truncations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

variable {b c : ℝ} {F : H n → ℂ → H n} {z : ℂ}

def avg (f : H n → ℝ) : ℝ := ∫ v in ball (0:H n) 1, kernel v * f v

def finiteOnBall (f : H n → ℝ) : Prop :=
  IntegrableOn (fun v ↦ kernel v * f v) (ball (0:H n) 1) volume

theorem avg_const (n : ℕ) (b : ℝ) : avg (n := n) (fun _ ↦ b) = b := by
  rw [avg,integral_mul_const,kernel_unit,one_mul]

theorem finite_const (n : ℕ) (b : ℝ) : finiteOnBall (n := n) (fun _ ↦ b) :=
  ((kernel_smooth.continuous.integrable_of_hasCompactSupport kernel_compact).mul_const b).integrableOn

theorem avg_le (hf : finiteOnBall f) (hg : finiteOnBall g)
    (h : ∀ v ∈ closedBall 0 1, f v ≤ g v) : avg f ≤ avg g :=
  setIntegral_mono_on hf hg measurableSet_ball fun v hv ↦
    mul_le_mul_of_nonneg_left (h _ (ball_subset_closedBall hv)) (kernel_nonneg v)

theorem bounded_mul {X : Type} [MeasurableSpace X] {μ : Measure X} {h : X → ℝ} {G : X → H n}
    (hh : Integrable h μ) (hG : Measurable G) :
    Integrable (fun v ↦ kernel (G v) * h v) μ := by
  apply hh.bdd_mul ((kernel_smooth.continuous.measurable.comp hG).aestronglyMeasurable)
    (c := (mass n)⁻¹)
  filter_upwards with v
  rw [comp_apply,Real.norm_of_nonneg (kernel_nonneg _)]
  exact kernel_upper _

theorem finite_cut_comp {f' : H n → H n} (hu : UpperSemicontinuousOn u U)
    (hf : Continuous f') (hm : MapsTo f' (closedBall 0 1) U) (b : ℝ) :
    finiteOnBall (fun v ↦ cut b u (f' v)) :=
  bounded_mul (G := id) (cut_integrable (isCompact_closedBall _ _) (hu.comp hf.continuousOn hm)
    ball_subset_closedBall measurableSet_ball measure_ball_lt_top b) measurable_id

theorem avg_fubini (hu : UpperSemicontinuousOn u U)
    (hc : Continuous (uncurry F)) (hr : 0 ≤ r)
    (hm : ∀ v ∈ closedBall 0 1,MapsTo (F v) (closedBall z r) U) (b : ℝ) :
    finiteOnBall (fun v ↦ circleAverage (cut b u ∘ F v) z r) ∧
    avg (fun v ↦ circleAverage (cut b u ∘ F v) z r) =
      circleAverage (fun w ↦ avg (fun v ↦ cut b u (F v w))) z r := by
  let K := closedBall (0:H n) 1 ×ˢ Icc 0 (2*π)
  let G := fun p : H n × ℝ ↦ F p.1 (circleMap z r p.2)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hG : Continuous G := hc.comp (continuous_fst.prodMk
    ((continuous_circleMap _ _).comp continuous_snd))
  have hm' : MapsTo G K U :=
    fun _ hp ↦ hm _ hp.1 (sphere_subset_closedBall (circleMap_mem_sphere _ hr _))
  have hi : Integrable (fun p : H n × ℝ ↦ kernel p.1 * cut b u (G p))
      ((volume.restrict (ball (0:H n) 1)).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact bounded_mul (cut_integrable hk (hu.comp hG.continuousOn hm')
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self) (measurableSet_ball.prod measurableSet_Ioc)
      (lt_of_le_of_lt (measure_mono (prod_mono ball_subset_closedBall Ioc_subset_Icc_self))
        hk.measure_lt_top) b) measurable_fst
  have he (v : H n) :
      kernel v * circleAverage (cut b u ∘ F v) z r =
        (2*π)⁻¹ * ∫ t in Ioc 0 (2*π),kernel v * cut b u (G (v,t)) := by
    rw [circleAverage_def, smul_eq_mul,intervalIntegral.integral_of_le (by positivity),
      integral_const_mul, mul_left_comm]
    rfl
  constructor
  · simp only [finiteOnBall,IntegrableOn,he]
    exact hi.integral_prod_left.const_mul _
  · simp only [avg,he]
    rw [integral_const_mul, integral_integral_swap
      (f := fun v t ↦ kernel v * cut b u (G (v,t))) hi,
      circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity)]

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
