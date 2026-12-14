module

public import ANNS.ChapterI.RadialRemainder

/-! # ANNS (58) · Lelong–Poincaré on arbitrary compactly supported tests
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

variable {f : ℂ → ℂ} {p : ℂ} {S : Finset ℂ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : ℂ → E}

theorem integrate_poles (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (f : ℂ → ℂ)
    (S : Finset ℂ) :
    (∫ z,poles f S z • Δ φ z) = (4 * π) • ∑ w ∈ S,weight f w • φ w := by
  simp only [poles,Finset.sum_smul,mul_smul]
  rw [← mul_smul (4:ℝ) π,integral_finsetSum (f := fun w z ↦ weight f w • logDist w z • Δ φ z) S (fun w _ ↦ (logDist_int hφ hK w).smul (weight f w)),
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_smul,fundamental_solution hφ hK,smul_comm]

theorem integrate_log (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hz : ∀ z ∈ tsupport φ,f z = 0 → z ∈ S) :
    (∫ z,log (‖f z‖^2) • Δ φ z) = (4 * π) • ∑ w ∈ S,weight f w • φ w := by
  obtain ⟨g,hg,he⟩ := decomposition hf hU hp hn hs hz
  have e : (fun z ↦ log (‖f z‖^2) • Δ φ z) =ᵐ[volume]
      fun z ↦ g z • Δ φ z + poles f S z • Δ φ z := by
    filter_upwards [he] with z h
    by_cases h' : z ∈ tsupport φ
    · rw [h h',add_smul]
    simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (Δ φ) from fun h ↦ h' (tsupport_lap hφ h))]
  have i₁ := int_on_support hK (hg.continuousOn.integrableOn_compact (μ := volume) hK)
    (lap_smooth hφ).continuous (tsupport_lap hφ)
  have i₂ : Integrable (fun z ↦ poles f S z • Δ φ z) := by
    simp only [poles,Finset.sum_smul,mul_smul]
    exact integrable_finsetSum _ (fun w _ ↦ (logDist_int hφ hK w).smul (weight f w))
  rw [integral_congr_ae e,integral_add i₁ i₂,harmonic_integral hφ hK hg,zero_add,
    integrate_poles hφ hK]

theorem log_L1 (h : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) :
    LocallyIntegrableOn (fun z ↦ log (‖f z‖^2)) U := by
  rw [show (fun z ↦ log (‖f z‖^2)) = realPart (logSq f) from funext
    fun z ↦ (logSq_real _ z).symm]
  exact (lemma_I_9_4 h hU.isPreconnected (mini_exercise_9_5_subharmonic h hf.differentiableOn)
    ⟨p,hp,by rw [logSq,ite_eq_right hn];exact WithBot.coe_ne_bot⟩).1

end Radial

end ANNS.OneVariable
