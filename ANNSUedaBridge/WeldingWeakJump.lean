module

public import ANNSUedaBridge.WeldingTestEquation

/-! # ANNS III.3.11. Weak gluing with only a vanishing jump. -/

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

/-- A bounded field with matching traces in the form of vanishing jumps.
A trace on the seam need not be specified. -/
theorem weak_across (hr : 0 < r) (i : IntegrableOn f (ball 0 r))
    (k : IntegrableOn h (ball 0 r)) (b : ∀ z ∈ ball (0:ℂ) r, ‖f z‖ ≤ B)
    (d : ∀ z ∈ ball (0:ℂ) r, z.im ≠ 0 → DifferentiableAt ℝ f z ∧ CR₂ f z = h z)
    (j : ∀ p : ℝ, (p:ℂ) ∈ ball (0:ℂ) r → NoJump f p) :
    SolvesOn f h (ball 0 r) := by
  intro F a v u
  obtain ⟨A,w⟩ := test_bound v a.continuous u b
  obtain ⟨m,n⟩ := test_integrals isOpen_ball i k a v u
  have e := test_derivative d a u
  have t := zero_green hr ((test_support f F).trans u)
    (test_derivable (fun z l p => (d z l p).1) a u)
    ((m.add n).congr e.symm) w (test_jump isOpen_ball j b a.continuous u)
  rw [integral_congr_ae e,integral_add m n] at t
  exact eq_neg_of_add_eq_zero_left t

end Welding
end
end ANNS.ChapterIII.Dynamics
