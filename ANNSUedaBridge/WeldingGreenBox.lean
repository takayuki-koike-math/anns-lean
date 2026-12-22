module

public import ANNSUedaBridge.WeldingAreaBox

/-! # ANNS III.3.11. The rectangle formula with compact support on the vertical sides. -/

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

def lineIntegral (v : ℂ → ℂ) (r s : ℝ) :=
  ∫ t : ℝ in -r..r, v (t + s * I)

def toSeam (v : ℂ → ℂ) (z : ℂ) := I * CR₂ v z

theorem toSeam_eq (v : ℂ → ℂ) :
    (fun z => I • fderiv ℝ v z 1 - fderiv ℝ v z I) = toSeam v := by
  ext1 z
  rw [toSeam,CR₂,mul_add,← mul_assoc,Complex.I_mul_I,neg_one_mul,smul_eq_mul,sub_eq_add_neg]

theorem box_boundary (hr : 0 < r) (k : p ≤ q)
    (s : ∀ z, r ≤ ‖z‖ → F z = 0)
    (a : ∀ z : ℂ, z.im ∈ Icc p q → DifferentiableAt ℝ F z)
    (b : Integrable (toSeam F)) :
    lineIntegral F r p - lineIntegral F r q = ∫ z in box r p q, toSeam F z := by
  have i : DifferentiableOn ℝ F
      (Complex.reProdIm (uIcc (-r) r) (uIcc p q)) := by
    rw [uIcc_of_le k]
    intro z hz
    exact (a z hz.2).differentiableWithinAt
  have w := Complex.integral_boundary_rect_of_differentiableOn_real F
    ⟨-r,p⟩ ⟨r,q⟩ i (by rw [toSeam_eq];exact b.integrableOn)
  have e (y : ℝ) : F (↑r + y * I) = 0 := s _ (by
    simpa using Complex.re_le_norm (↑r + y * I))
  have j (y : ℝ) : F (↑(-r) + y * I) = 0 := s _ (by
    simpa [abs_of_pos hr] using Complex.abs_re_le_norm (↑(-r) + y * I))
  rw [area_box b.integrableOn hr.le k]
  have m (z : ℂ) : I • fderiv ℝ F z 1 - fderiv ℝ F z I = toSeam F z :=
    congrFun (toSeam_eq F) z
  simp only [m,e,j] at w
  simpa [lineIntegral] using w

end Welding
end
end ANNS.ChapterIII.Dynamics
