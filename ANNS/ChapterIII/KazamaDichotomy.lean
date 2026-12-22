module

public import ANNS.ChapterIII.KazamaQuotient

/-! # ANNS III.2.198. Equivalent analytic and topological conditions on the right side of (234) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

theorem quotient_mk (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) (f : Space starPlane) :
    quotient p hu d ((operator p).range.mkQ f) = mean f := rfl

theorem quotient_symm (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) (c : ℂ) :
    (quotient p hu d).symm c = (operator p).range.mkQ (constants c) := rfl

theorem finite_iff (p : stable u starPlane) (hu : ‖u‖ = 1) (k : Nonresonant u) :
    FiniteDimensional ℂ (Coker p) ↔ Bound u := by
  refine ⟨fun h => (closed_iff p hu k).mp (if_finite p h),fun d => ?_⟩
  exact Module.Finite.of_injective (quotient p hu d).toLinearEquiv.toLinearMap (quotient p hu d).injective

theorem hausdorff_iff (p : stable u starPlane) (hu : ‖u‖ = 1) (k : Nonresonant u) :
    T2Space (Coker p) ↔ Bound u := by
  refine ⟨fun h => (closed_iff p hu k).mp (if_hausdorff p h),fun d => ?_⟩
  let := (finite_iff p hu k).mpr d
  exact FiniteCodimension.cokernel_t2_frechet (operator p)

theorem dimension (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) :
    Module.finrank ℂ (Coker p) = 1 :=
  (quotient p hu d).toLinearEquiv.finrank_eq.trans (Module.finrank_self _)

theorem dichotomy (i : Irrational θ) :
    let p := stable_star (phase_ne θ)
    (Bound (phase θ) → Nonempty (Coker p ≃L[ℂ] ℂ) ∧ Module.finrank ℂ (Coker p) = 1) ∧
    (¬ Bound (phase θ) → ¬ T2Space (Coker p) ∧ ¬ FiniteDimensional ℂ (Coker p)) :=
  ⟨fun d => ⟨⟨quotient _ (phase_norm θ) d⟩,dimension _ (phase_norm θ) d⟩,wild_phase i⟩

end ANNS.ChapterIII.Kazama

