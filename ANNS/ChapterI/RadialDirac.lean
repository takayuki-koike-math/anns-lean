module

public import ANNS.ChapterI.RadialMass
public import ANNS.ChapterI.RadialParts
public import ANNS.ChapterI.SubharmonicCurrent

/-! # Appendix pp.855–856 · the logarithmic fundamental solution on ℂ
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

def logDist (c z : ℂ) : ℝ := Real.log (sqr c z)

theorem logSq_real (f : ℂ → ℂ) (z : ℂ) :
    realPart (logSq f) z = Real.log (‖f z‖^2) := by
  by_cases h : f z = 0 <;> simp [realPart,logSq,h]

theorem logDist_L1 (c : ℂ) : LocallyIntegrable (logDist c) := by
  have he : logDist c = realPart (logSq (fun z ↦ z-c)) :=
    funext fun z ↦ (logSq_real (fun w ↦ w-c) z).symm
  rw [he,← locallyIntegrableOn_univ]
  have hh := mini_exercise_9_5_subharmonic isOpen_univ
    (show DifferentiableOn ℂ (fun z ↦ z-c) univ by fun_prop)
  exact (lemma_I_9_4 isOpen_univ isPreconnected_univ hh
    ⟨c+1,mem_univ _,by simp [logSq]⟩).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℂ → E}

theorem logDist_int (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (c : ℂ) :
    Integrable (fun z ↦ logDist c z • Δ φ z) :=
  int_on_support hK ((logDist_L1 c).integrableOn_isCompact hK) (lap_smooth hφ).continuous
    (tsupport_lap hφ)

theorem logDist_limit (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (c : ℂ) :
    Tendsto (fun a ↦ ∫ z,potential a c z • Δ φ z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z,logDist c z • Δ φ z)) := by
  have hn : ∀ᵐ z ∂(volume : Measure ℂ),0 < sqr c z := by
    filter_upwards [show ∀ᵐ z ∂volume,z ≠ c by simp [ae_iff]] with z hz using
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖logDist c z • Δ φ z‖) _ _ (logDist_int hφ hK c).norm
  · filter_upwards [hn] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hz))] with a ha he
    exact congrArg (fun x : ℝ ↦ x • Δ φ z) (L_log (show 0 < a from ha)
      (by change a < sqr c z / 2 at he;linarith : 2*a ≤ sqr c z)).symm
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact ((potential_smooth ha c).continuous.smul
      (lap_smooth hφ).continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with a ha he
    filter_upwards [hn] with z hz
    simp only [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (L_bounds ha hz
      (by change a < (1:ℝ)/2 at he;linarith)) (norm_nonneg _)

theorem fundamental_solution [CompleteSpace E] (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (c : ℂ) :
    (∫ z,logDist c z • Δ φ z) = (4 * π) • φ c := by
  apply tendsto_nhds_unique (logDist_limit hφ hK c)
  rw [mul_smul]
  refine ((shell_limit hφ.continuous c).const_smul (4 : ℝ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [lap_moving hφ hK (fun _ _ ↦ (potential_smooth ha c).contDiffAt),← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [lap_potential ha,mul_smul])

end Radial

end ANNS.OneVariable
