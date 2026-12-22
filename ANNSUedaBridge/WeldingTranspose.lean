module

public import ANNSUedaBridge.WeldingKernelPair

/-! # ANNS III.3.11. Transposing the Cauchy transform of Exercise II.1(i). -/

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

theorem transform_swap (a : Continuous F) (b : HasCompactSupport F)
    (i : Continuous G) (j : HasCompactSupport G) :
    (∫ z, transform G z * F z) = - ∫ z, transform F z * G z := by
  have u := integral_integral_swap (kernel_pair a b i j)
  have k (y x : ℂ) : (y-x)⁻¹ * G y * F x = -((x-y)⁻¹ * F x) * G y := by
    rw [← neg_sub x y,inv_neg];ring
  have m (y : ℂ) : (∫ x, (y-x)⁻¹ * G y * F x) = transform F y * G y := by
    rw [show (fun x => (y-x)⁻¹ * G y * F x) = (fun x => -((x-y)⁻¹ * F x) * G y) from funext (k y)]
    rw [integral_mul_const,integral_neg,transform_eq]
  simp_rw [m] at u
  rw [← u,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_mul_const,transform_eq,neg_mul]

def solveCR (G : ℂ → ℂ) (z : ℂ) := (2 * Real.pi : ℂ)⁻¹ * transform G z

theorem solveCR_smooth {N : ℕ∞} (a : ContDiff ℝ N G) (b : HasCompactSupport G) :
    ContDiff ℝ N (solveCR G) :=
  contDiff_const.mul (b.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) kernel_L1 a)

end Welding
end
end ANNS.ChapterIII.Dynamics
