module

public import ANNS.ChapterI.GraphCoreTheorem
public import ANNS.ChapterI.ExteriorTestHarmonic
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.MeasureTheory.Function.L2Space

/-! # I.8.63. The inverse of one minus the scalar Laplacian on Schwartz functions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.EuclideanGraph

open Filter Topology MeasureTheory TopologicalSpace ExteriorSymbol ExteriorDerivative
open scoped InnerProductSpace SchwartzMap Laplacian Distributions ContDiff Classical ComplexConjugate

open SchwartzMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def symbol (x : E) : ℝ := 1+(2*Real.pi)^2*‖x‖^2

omit [FiniteDimensional ℝ E] in
theorem inverse_symbol : HasTemperateGrowth (fun x : E ↦ (symbol x)⁻¹) := by
  have h := (hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp
    (show HasTemperateGrowth (fun x : E ↦ (2*Real.pi) • x) by fun_prop)
  simpa only [Function.comp_def,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.rpow_neg_one,symbol] using h

variable [MeasurableSpace E] [BorelSpace E]
theorem symbol_action (f : 𝓢(E,F)) : fourierMultiplierCLM F (symbol : E → ℝ) f=f-Δ f := by
  have hg : HasTemperateGrowth (fun x : E ↦ ‖x‖^2) := by fun_prop
  have he : (symbol : E → ℝ)=(fun _ ↦ 1: E → ℝ)+(2*Real.pi)^2 • (fun x ↦ ‖x‖^2) := rfl
  have ha {g h : E → ℝ} (h₁ : HasTemperateGrowth g) (h₂ : HasTemperateGrowth h) :
      fourierMultiplierCLM F (g+h) f=fourierMultiplierCLM F g f+fourierMultiplierCLM F h f := by
    simp [fourierMultiplierCLM_apply,smulLeftCLM_add h₁ h₂]
  rw [he,ha (by fun_prop) (by fun_prop),fourierMultiplierCLM_const,
    fourierMultiplierCLM_smul hg,laplacian_eq_fourierMultiplierCLM]
  simp

theorem resolvent_surjective (f : 𝓢(E,F)) : ∃ g : 𝓢(E,F),g-Δ g=f := by
  refine ⟨fourierMultiplierCLM F (fun x ↦ (symbol x)⁻¹) f,?_⟩
  rw [← symbol_action,fourierMultiplierCLM_fourierMultiplierCLM_apply
    (show HasTemperateGrowth (symbol : E → ℝ) by unfold symbol; fun_prop) inverse_symbol]
  have he : (symbol : E → ℝ)*(fun x ↦ (symbol x)⁻¹)=(fun _ ↦ 1) := by
    funext x
    exact mul_inv_cancel₀ (show symbol x ≠ 0 by unfold symbol; positivity)
  rw [he,fourierMultiplierCLM_const]
  simp

end ANNS.EuclideanGraph
