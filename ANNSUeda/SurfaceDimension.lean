module

public import UedaTypeLinearization.ANNS.UedaRiemann
public import Mathlib.RingTheory.KrullDimension.Regular

/-! # ANNS IV.8.13. Reduced local dimension of a smooth curve. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


theorem dim_of_succ (a : WithBot ℕ∞) (h : a + 1 = 2) : a = 1 := by
  have hb : a ≠ ⊥ := by rintro rfl; simp at h
  lift a to ℕ∞ using hb
  have he : a + 1 = 2 := WithBot.coe_injective (by simpa using h)
  have ht : a ≠ ⊤ := by rintro rfl; simp at he
  lift a to ℕ using ht
  have hj : a+1 = 2 := by exact_mod_cast he
  rw [show a = 1 by omega]
  rfl

theorem principal_dimension (x : ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)))
    (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ringKrullDim (↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) ⧸ Ideal.span {x}) = 1 := by
  let R := HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)
  let := Background.surfacePointNoetherian_unconditional X p
  let : NoZeroDivisors R := (analyticPlaneSurfaceEquiv
    Background.planeHolomorphicAnalytic_proved p).symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  apply dim_of_succ
  exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hx) hu).trans
      (Background.surfacePointKrullDimensionTwo_unconditional X p)

end
end ANNS.ChapterIV.SmoothCurve
