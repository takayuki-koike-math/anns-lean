module

public import ANNS.ChapterI.WirtingerCurrent
public import ANNS.ChapterI.RadialDivisor

/-! # I.9.5 · the Lelong–Poincaré equality in the strong dual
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
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}
open scoped ContDiff Laplacian
open Radial TopologicalSpace
variable {Ω : Opens ℂ}

variable {f : ℂ → ℂ} {p : ℂ}

/-- The left hand side of (58). The two derivatives are transposed onto the test function. -/
def lelongPoincare (Ω : Opens ℂ) (f : ℂ → ℂ) : StrongDual ℂ (Test Ω) :=
  (2 * (π : ℂ))⁻¹ • iDDbar Ω (fun z ↦ log (‖f z‖^2))

theorem mini_exercise_9_5 (hf : AnalyticOnNhd ℂ f Ω) (hΩ : IsConnected (Ω : Set ℂ))
    (hp : p ∈ Ω) (hn : f p ≠ 0) :
    lelongPoincare Ω f = divisorCurrent hf hΩ hp hn := by
  ext φ
  let S := (zeros_finite hf hΩ hp hn φ.hasCompactSupport.isCompact φ.tsupport_subset).toFinset
  have hz : ∀ z ∈ tsupport φ,f z = 0 → z ∈ S := by
    intro z hz h
    exact Set.Finite.mem_toFinset _ |>.mpr ⟨hz,h⟩
  have he := integrate_log hf hΩ hp hn φ.contDiff φ.hasCompactSupport φ.tsupport_subset hz
  change (2 * (π : ℂ))⁻¹ * iDDbar Ω (fun z ↦ log (‖f z‖^2)) φ = _
  rw [iDDbar_apply (log_L1 Ω.isOpen hf hΩ hp hn),he,divisorCurrent_finite]
  simp only [weight,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  change (2 * (π : ℂ))⁻¹ * ((2 : ℂ)⁻¹ * (4 * (π : ℂ) * _)) = _
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

end ANNS.OneVariable
