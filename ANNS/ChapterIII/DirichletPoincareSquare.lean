module

public import ANNS.ChapterIII.DirichletCurl

/-! # ANNS III.2.176. Mean squares on finite-measure sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

namespace Poincare


variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {k : Y → ℝ}

theorem variance (hi : Integrable k μ) (hj : Integrable (fun y => k y ^ 2) μ) (a : ℝ) :
    (∫ y, (k y - a) ^ 2 ∂μ) =
    (∫ y, k y ^ 2 ∂μ) - 2 * a * (∫ y,k y ∂μ) + μ.real univ * a ^ 2 := by
  have e (y : Y) : (k y-a)^2 = k y^2 - 2*a*k y + a^2 := by ring
  simp_rw [e]
  have hw : Integrable (fun y => k y ^ 2 - 2*a*k y) μ := hj.sub (hi.const_mul (2*a))
  rw [integral_add hw (integrable_const _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_const,smul_eq_mul]

theorem square_one (hμ : μ.real univ = 1) (hi : Integrable k μ)
    (hj : Integrable (fun y => k y ^ 2) μ) :
    (∫ y,k y ∂μ) ^ 2 ≤ ∫ y,k y ^ 2 ∂μ := by
  have h : (0:ℝ) ≤ ∫ y, (k y - ∫ y,k y ∂μ) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [variance hi hj,hμ] at h
  linarith

theorem center_le (hμ : 0 < μ.real univ) (hi : Integrable k μ)
    (hj : Integrable (fun y => k y ^ 2) μ) (a : ℝ) :
    μ.real univ * (a - (∫ y,k y ∂μ) / μ.real univ) ^ 2 ≤ ∫ y,(k y - a)^2 ∂μ := by
  let m := (∫ y,k y ∂μ) / μ.real univ
  have he : ∫ y,k y ∂μ = m * μ.real univ := (div_mul_cancel₀ _ hμ.ne').symm
  have h : 0 ≤ ∫ y,(k y - m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [variance hi hj,he] at h
  change μ.real univ * (a - m) ^ 2 ≤ _
  rw [variance hi hj,he]
  linarith

end Poincare

end Planar

end ANNS.ChapterIII.Uniformization
