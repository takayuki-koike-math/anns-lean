module

public import ANNSUedaBridge.WeldingReflectNorm

/-! # ANNS III.3.11. The reflected Cauchy–Riemann error. -/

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

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

def axisMirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

def upperCut (f : ℂ → ℂ) (z : ℂ) := if 0 < z.im then f z else 0

theorem axisMirror_diff (a : DifferentiableAt ℝ f (conj z)) :
    DifferentiableAt ℝ (axisMirror f) z ∧ CR₂ (axisMirror f) z = conj (CR₂ f (conj z)) := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have t := C.hasFDerivAt.comp z (a.hasFDerivAt.comp z C.hasFDerivAt)
  refine ⟨t.differentiableAt,?_⟩
  change CR₂ (C ∘ f ∘ conj) z = _
  rw [CR₂,t.fderiv,CR₂]
  simp [C]

theorem axisMirror_smooth (a : ContDiffAt ℝ N f 0) : ContDiffAt ℝ N (axisMirror f) 0 := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have b : ContDiffAt ℝ N f (C 0) := by rwa [map_zero]
  exact C.contDiff.contDiffAt.comp 0 (b.comp _ C.contDiff.contDiffAt)

theorem CR₂_post (i : DifferentiableAt ℝ F z) (a : DifferentiableAt ℂ h (F z)) :
    CR₂ (h ∘ F) z = deriv h (F z) * CR₂ F z := by
  have t := (a.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z i.hasFDerivAt
  rw [CR₂,t.fderiv,CR₂]
  change fderiv ℝ F z 1 * deriv h (F z) + I * (fderiv ℝ F z I * deriv h (F z)) = _
  ring

end Welding
end
end ANNS.ChapterIII.Dynamics
