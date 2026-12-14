module

public import ANNS.ChapterI.ShellScale
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Continuity and Lebesgue point estimates for the smooth annular means
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

theorem shell_bound : ∃ B : ℝ,0 < B ∧ ∀ a : ℝ,0 < a → ∀ z x,‖shell a z x‖ ≤ B / a := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    bump_smooth.continuous.continuousOn
  refine ⟨max B 1,by positivity,?_⟩
  intro a ha z x
  rw [shell,Function.comp_apply,k,norm_div,Real.norm_of_nonneg ha.le]
  apply div_le_div_of_nonneg_right _ ha.le
  rcases le_or_gt (sqr z x / a) 2 with h|h
  · exact (hB _ ⟨div_nonneg (sq_nonneg _) ha.le,h⟩).trans (le_max_left _ _)
  rw [bump_zero h,norm_zero]
  positivity

theorem mean_congr {g : ℂ → ℝ} (ha : 0 < a) (h : EqOn v g (disk a z)) :
    mean a v z = mean a g z := by
  unfold mean
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change shell a z y * v y = shell a z y * g y
  by_cases hy : y ∈ disk a z
  · rw [h hy]
  rw [show shell a z y = 0 from image_eq_zero_of_notMem_tsupport
    (fun h ↦ hy (shell_support ha z h)),zero_mul,zero_mul]

theorem global_cont (hv : Integrable v) (ha : 0 < a) : Continuous (mean a v) := by
  obtain ⟨B,_,hb⟩ := shell_bound
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt mean
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ B/a * ‖v x‖) ?_ ?_ (hv.norm.const_mul _) ?_
  · exact Eventually.of_forall fun w ↦
      ((shell_smooth a w).continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  · exact Eventually.of_forall fun w ↦ Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _ ha w x) (norm_nonneg _)
  · apply Eventually.of_forall
    intro x
    simp_rw [shell_symm a _ x]
    exact (shell_smooth a x).continuous.continuousAt.tendsto.mul_const _

theorem disk_area (ha : 0 < a) (z : ℂ) :
    volume.real (disk a z) = 2 * π * a := by
  rw [disk,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt (by positivity)]
  simp
  ring

theorem mean_error {B : ℝ} (ha : 0 < a) (hv : Integrable v)
    (hb : ∀ x,‖shell a z x‖ ≤ B / a) :
    ‖mean a v z - v z‖ ≤ 2 * B * ⨍ y in disk a z, ‖v y - v z‖ := by
  have hm : Integrable (fun x ↦ shell a z x * v x) :=
    mean_int (hv.locallyIntegrable.locallyIntegrableOn univ) ha (subset_univ _)
  have hi := (shell_int ha z).mul_const (v z)
  let F := fun x ↦ shell a z x * (v x - v z)
  have e : mean a v z - v z = π⁻¹ * ∫ x,F x := by
    simp only [F,mul_sub,mean]
    rw [integral_sub hm hi,integral_mul_const,shell_mass ha]
    field_simp
  have H : IntegrableOn (fun y ↦ ‖v y - v z‖) (disk a z) :=
    (hv.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have he : (∫ x in disk a z,F x) = ∫ x,F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [F,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (shell a z)
      from fun h ↦ hx (shell_support ha z h))]
  rw [e,← he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ π⁻¹)]
  have hle : ‖∫ y in disk a z,F y‖ ≤ ∫ y in disk a z,B/a * ‖v y - v z‖ := by
    apply norm_integral_le_of_norm_le (H.const_mul _)
    exact Eventually.of_forall fun x ↦ by
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ π⁻¹)).trans_eq
  rw [integral_const_mul,setAverage_eq,disk_area ha,smul_eq_mul]
  field_simp

end Radial

end ANNS.OneVariable
