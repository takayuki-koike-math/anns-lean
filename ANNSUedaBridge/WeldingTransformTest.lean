module

public import ANNSUedaBridge.WeldingTranspose

/-! # ANNS III.3.11. Matching the Wirtinger normalization in Exercise II.1(i). -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open ANNS.OneVariable ANNS.OneVariable.Radial

theorem CR₂_dbar (ψ : Test (⊤ : Opens ℂ)) : CR₂ ψ = fun z => 2 * dbar ψ z := by
  ext1 z
  simp only [dbar,ContinuousLinearMap.comp_apply,testScale_apply,add_apply,
    smul_apply,smul_eq_mul,direction_apply,CR₂]
  change _ = 2 * ((2:ℂ)⁻¹ * (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I))
  ring

theorem CR₂_test (a : ContDiff ℝ ∞ F) (b : HasCompactSupport F) :
    Continuous (CR₂ F) ∧ HasCompactSupport (CR₂ F) := by
  let ψ : Test (⊤ : Opens ℂ) := ⟨F,a,b,Set.subset_univ _⟩
  have i : CR₂ F = fun z => 2 * dbar ψ z := CR₂_dbar ψ
  rw [i]
  exact ⟨continuous_const.mul (dbar ψ).contDiff.continuous,
    (dbar ψ).hasCompactSupport.mono fun z hz h => hz (by simp [h])⟩

theorem transform_CR₂ (a : ContDiff ℝ ∞ F) (b : HasCompactSupport F) (x : ℂ) :
    transform (CR₂ F) x = (2 * Real.pi : ℂ) * F x := by
  let ψ : Test (⊤ : Opens ℂ) := ⟨F,a,b,Set.subset_univ _⟩
  have i : CR₂ F = fun z => 2 * dbar ψ z := CR₂_dbar ψ
  have h (z : ℂ) : (z-x)⁻¹ * CR₂ F z = 2 * ((z-x)⁻¹ * dbar ψ z) := by
    rw [i];ring
  rw [transform_eq]
  simp_rw [h]
  rw [integral_const_mul,kernel_dbar]
  change -((2:ℂ) * (-Real.pi * F x)) = _
  ring

end Welding
end
end ANNS.ChapterIII.Dynamics
