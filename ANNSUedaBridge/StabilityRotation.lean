module

public import ANNSUedaBridge.StabilitySeries

/-! # ANNS III.3.11. Control by the ratio between perturbation and arithmetic constants. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}

open Schroeder
variable {r t s ε δ : ℝ} {b a : ℕ → ℂ} {f g : ℂ → ℂ} {μ : ℂ} {p : Series}

def scaledGap (μ : ℂ) (δ ε : ℝ) (n : ℕ) := gap μ n * ε / δ

theorem spaced_gap (hu : ‖μ‖ = 1) (hd : 0 < δ) (ha : 0 < ε) (hk : 1 ≤ K)
    (hg : ∀ j : ℕ, 0 < j → K^2 / ε * δ ≤ gap μ j * (j:ℝ)^2) :
    Spaced (scaledGap μ δ ε) K := by
  refine ⟨hk,?_,?_⟩
  · intro p k h _
    unfold scaledGap
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gap_sub hu h.le) ha.le) hd.le
  intro j hj
  have t := hg j hj
  unfold scaledGap
  field_simp at t ⊢
  exact t

theorem recurrence (hu : ‖μ‖ = 1) (hd : 0 < δ) (ha : 0 < ε)
    (u : ∀ j, 2 ≤ j → ‖a j‖ ≤ δ) (h : Recursion a μ b) (n : ℕ) (hn : 2 ≤ n) :
    scaledGap μ δ ε (n-1) * ‖b n‖ ≤ ε * coefficientSum (fun i => ‖b i‖) n := by
  have t := h.magnitude (e:=gap μ) (M:=1) (R:=δ) (fun j hj => by simpa using u j hj)
    (fun _ hj => (gap_eq hu hj).le) n hn
  simp only [weightedCoefficientSum,one_pow,mul_one,← Finset.mul_sum] at t
  rw [scaledGap,coefficientSum]
  calc
    _ = (gap μ (n-1) * ‖b n‖) * ε / δ := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t ha.le) hd.le).trans_eq
      (by field_simp)

end Stability
end
end ANNS.ChapterIII.Dynamics
