module

public import ANNSUedaBridge.WeldingJumpProduct

/-! # ANNS III.3.11. Support and boundedness of the tested field. -/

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

theorem test_support (f F : ℂ → ℂ) : tsupport (f*F) ⊆ tsupport F :=
  closure_mono fun z hz h => hz (by simp [h])

theorem test_bound (k : HasCompactSupport F) (c : Continuous F) (l : tsupport F ⊆ D)
    (b : ∀ z ∈ D, ‖f z‖ ≤ B) :
    ∃ A : ℝ, ∀ z, ‖(f*F) z‖ ≤ A := by
  obtain ⟨A,w⟩ := (show IsCompact (tsupport F) from k).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max 0 (|B| * A),fun z => ?_⟩
  by_cases h : F z = 0
  · simp [h]
  have m := subset_tsupport F h
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_mul ((b z (l m)).trans (le_abs_self _)) (w z m) (norm_nonneg _) (abs_nonneg _)).trans
    (le_max_right _ _)

theorem test_derivable (i : ∀ z ∈ D, z.im ≠ 0 → DifferentiableAt ℝ f z)
    (c : ContDiff ℝ ∞ F) (l : tsupport F ⊆ D)
    (z : ℂ) (h : z.im ≠ 0) : DifferentiableAt ℝ (f*F) z := by
  by_cases m : z ∈ D
  · exact (i z m h).mul (c.differentiable (by simp) z)
  exact (differentiableAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun e => m (l (test_support f F e))))

end Welding
end
end ANNS.ChapterIII.Dynamics
