module

public import ANNSUedaBridge.WeldingTestSupport

/-! # ANNS III.3.11. Integrable tested derivatives on the two sides. -/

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

theorem test_integrals (o : IsOpen D) (i : IntegrableOn f D) (j : IntegrableOn h D)
    (a : ContDiff ℝ ∞ F) (k : HasCompactSupport F) (l : tsupport F ⊆ D) :
    Integrable (fun z => f z * CR₂ F z) ∧ Integrable (fun z => F z * h z) := by
  obtain ⟨m,n⟩ := CR₂_test a k
  constructor
  · apply (mul_int ((integrable_indicator_iff o.measurableSet).mpr i) m n).congr
    filter_upwards with z
    by_cases v : z ∈ D
    · rw [indicator_of_mem v]
    rw [CR₂_support _ _ (fun e => v (l e)),mul_zero,mul_zero]
  apply (mul_int ((integrable_indicator_iff o.measurableSet).mpr j) a.continuous k).congr
  filter_upwards with z
  by_cases v : z ∈ D
  · rw [indicator_of_mem v,mul_comm]
  have e : F z = 0 := by_contra fun w => v (l (subset_tsupport F w))
  rw [e,mul_zero,zero_mul]

theorem test_derivative (d : ∀ z ∈ D, z.im ≠ 0 → DifferentiableAt ℝ f z ∧ CR₂ f z = h z)
    (a : ContDiff ℝ ∞ F) (l : tsupport F ⊆ D) :
    CR₂ (f*F) =ᵐ[volume] (fun z => f z * CR₂ F z + F z * h z) := by
  filter_upwards [seam_null] with z hz
  by_cases i : z ∈ D
  · rw [CR₂_mul (d z i hz).1 (a.differentiable (by simp) z),(d z i hz).2]
  have m : z ∉ tsupport F := fun w => i (l w)
  have n : z ∉ tsupport (f*F) := fun w => m (test_support f F w)
  have e : F z = 0 := by_contra fun w => m (subset_tsupport F w)
  rw [CR₂_support _ _ n,CR₂_support _ _ m,e,mul_zero,zero_mul,add_zero]

end Welding
end
end ANNS.ChapterIII.Dynamics
