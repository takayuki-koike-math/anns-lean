module

public import ANNS.ChapterIII.AntitoneLocalLimit

/-! # ANNS III.2.118. A single integrable limit works for all tests in the smaller ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

theorem transfer_limit {F : ℕ → H n → ℝ} (hd : Antitone F) (hc : ∀ j,Continuous (F j))
    (hi : ∀ j,Integrable (F j)) {c : ℝ}
    (ht : Tendsto (fun j ↦ ∫ z,F j z) atTop (𝓝 c)) :
    ∃ f : H n → ℝ, Integrable f ∧ ∀ (φ : H n → ℝ),
      Continuous φ → HasCompactSupport φ →
        Tendsto (fun j ↦ ∫ z,F j z * φ z) atTop (𝓝 (∫ z,f z * φ z)) := by
  obtain ⟨f,hf,he⟩ := antitone_limit hd hc hi ht
  refine ⟨f,hf,fun φ hφ hk ↦ ?_⟩
  obtain ⟨b,hb⟩ := (hk.isCompact_range hφ).isBounded.exists_norm_le
  have h₀ := ((hi 0).norm.add hf.norm).mul_const b
  apply tendsto_integral_of_dominated_convergence _ (fun j ↦ ((hc j).mul hφ).aestronglyMeasurable) h₀
  · intro j
    filter_upwards [he] with z h
    have hm : Antitone (fun j ↦ F j z) := fun _ _ h ↦ hd h z
    have h₁ : f z ≤ F j z := hm.le_of_tendsto h j
    have h₂ : F j z ≤ F 0 z := hm (Nat.zero_le j)
    simp only [Pi.mul_apply,Pi.add_apply,norm_mul]
    refine mul_le_mul ?_ (hb _ (mem_range_self z)) (norm_nonneg _) (by positivity)
    simp only [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (f z),abs_nonneg (F 0 z)],
      by linarith [le_abs_self (F 0 z),abs_nonneg (f z)]⟩
  filter_upwards [he] with z h
  exact h.mul_const _

variable {T χ} (ht : TracePositive T) (a : Patch x r χ)

include ht a in
theorem finite_limit :
    ∃ f : H n → ℝ, Integrable f ∧ ∀ φ : RTest (disk x r),
      (pairing T χ (mult χ (fun z ↦ (φ z : ℂ))
        (Complex.ofRealCLM.contDiff.comp φ.contDiff))).re = ∫ z,f z * φ z := by
  have hr := a.pos
  have hsub : closedBall x r ⊆ disk x (2*r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨ψ,hp,he⟩ := bump (isCompact_closedBall _ _) hsub
  let F (j : ℕ) (z : H n) := regularized T χ (radius r j) z * ψ z
  have hd : Antitone F := by
    intro j k hj z
    by_cases hz : z ∈ disk x (2*r)
    · exact mul_le_mul_of_nonneg_right
        (compare_radius ht a hz (radius_pos hr _) (radius_anti hr.le hj)
          (radius_le hr.le _)) (hp z)
    simp [F,show ψ z = 0 from ψ.zero_on_compl hz]
  have hc (j) : Continuous (F j) := (regularized_continuous T χ _).mul ψ.continuous
  have hi (j) : Integrable (F j) :=
    (hc j).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  have h₀ := (weak_limit T χ ψ.contDiff ψ.hasCompactSupport).comp (radius_tendsto hr)
  obtain ⟨f,hf,h⟩ := transfer_limit hd hc hi h₀
  refine ⟨f,hf,fun φ ↦ ?_⟩
  apply tendsto_nhds_unique ((weak_limit T χ φ.contDiff φ.hasCompactSupport).comp (radius_tendsto hr))
  apply (h φ φ.continuous φ.hasCompactSupport).congr
  intro j
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ disk x r
  · simp only [F,he z (ball_subset_closedBall hz),mul_one]
  simp only [show φ z = 0 from φ.zero_on_compl hz,mul_zero]

end Regularization

end ANNS.ChapterIII.LocalDolbeault
