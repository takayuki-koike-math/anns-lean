module

public import ANNS.ChapterIII.DisconnectedZeros

/-! # ANNS III.2.99. Formula (58) on compact tests when the slice need not be connected -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Function Filter Topology OneVariable
open InnerProductSpace MeasureTheory Real Metric OneVariable.Radial
open scoped ContDiff Laplacian Classical ENat

variable {f φ : ℂ → ℂ} {S : Finset ℂ} {K : Set ℂ}

theorem line_log (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hf : AnalyticOnNhd ℂ f (tsupport φ)) (hn : ∀ z ∈ tsupport φ,analyticOrderAt f z ≠ ⊤) :
    (∫ z,log (‖f z‖^2) • Δ φ z) = (4 * (π:ℂ)) * sumDirac f φ := by
  let F := zeros_compact hf hn hk
  let S := F.toFinset
  have hz (z) (h : z ∈ tsupport φ) (he : f z = 0) : z ∈ S :=
    F.mem_toFinset.mpr ⟨h,he⟩
  have he : sumDirac f φ = ∑ z ∈ S,(OneVariable.multiplicity f z : ℂ) * φ z := by
    refine tsum_eq_sum (fun z h ↦ ?_)
    by_cases hv : φ z = 0
    · rw [hv,mul_zero]
    have ho : f z ≠ 0 := fun e ↦ h (hz z (subset_tsupport φ hv) e)
    simp [OneVariable.multiplicity,analyticOrderAt_eq_zero.mpr (.inr ho)]
  let g := fill (rest f S)
  have hg : HarmonicOnNhd g (tsupport φ) := harmonic_remainder hf hn hz
  have hI := int_on_support hk (hg.continuousOn.integrableOn_compact (μ := volume) hk)
    (lap_smooth hφ).continuous (tsupport_lap hφ)
  have hP : Integrable (fun z ↦ poles f S z • Δ φ z) := by
    simp only [poles,Finset.sum_smul,mul_smul]
    exact integrable_finsetSum _ (fun w _ ↦ (logDist_int hφ hk w).smul (weight f w))
  have h : (fun z ↦ log (‖f z‖^2) • Δ φ z) =ᵐ[volume]
      fun z ↦ g z • Δ φ z + poles f S z • Δ φ z := by
    filter_upwards [split_log hf hz] with z h
    by_cases h' : z ∈ tsupport φ
    · rw [h h',add_smul]
    simp [image_eq_zero_of_notMem_tsupport
      (show z ∉ tsupport (Δ φ) from fun h ↦ h' (tsupport_lap hφ h))]
  rw [integral_congr_ae h,integral_add hI hP,harmonic_integral hφ hk hg,zero_add,
    integrate_poles hφ hk,he]
  simp [weight,Complex.real_smul]

end ANNS.ChapterIII.Slicing
