module

public import ANNSUedaBridge.WeldingWeakJump

/-! # ANNS III.3.11. Local integrability under boundedness off the seam. -/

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

theorem integrable_off (d : ∀ z ∈ ball (0:ℂ) r, z.im ≠ 0 → DifferentiableAt ℝ f z)
    (b : ∀ z ∈ ball (0:ℂ) r, ‖f z‖ ≤ B) : IntegrableOn f (ball 0 r) := by
  let U := ball (0:ℂ) r ∩ {z | z.im ≠ 0}
  have u : MeasurableSet U :=
    measurableSet_ball.inter (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet
  have c : ContinuousOn f U := fun z hz => (d z hz.1 hz.2).continuousAt.continuousWithinAt
  have i : AEStronglyMeasurable f (volume.restrict (ball (0:ℂ) r)) := by
    have e : ball (0:ℂ) r =ᵐ[volume] U := by
      filter_upwards [seam_null] with z hz
      exact ⟨fun l => ⟨l,hz⟩,fun l => l.1⟩
    rw [Measure.restrict_congr_set e]
    exact c.aestronglyMeasurable u
  have m : IntegrableOn (fun _ : ℂ => B) (ball (0:ℂ) r) := integrableOn_const measure_ball_lt_top.ne
  refine Integrable.mono' m i ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact b z hz

theorem open_upper : IsOpen upperSide := isOpen_lt continuous_const Complex.continuous_im

end Welding
end
end ANNS.ChapterIII.Dynamics
