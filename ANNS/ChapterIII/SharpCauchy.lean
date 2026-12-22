module

public import ANNS.ChapterIII.PositiveCauchy

/-! # ANNS III.2.108. Inverting a strictly positive endomorphism on each finite-dimensional fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


open scoped ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}

def Strict (T : E →ₗ[ℂ] E) : Prop := ∀ x, x ≠ 0 → 0 < ⟪x,T x⟫_ℂ

theorem Strict.injective (h : Strict T) : Injective T := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_
  by_contra hn
  exact (h x hn).ne' (by rw [hx,inner_zero_right])

theorem Strict.nonneg (h : Strict T) : T.IsPositive := by
  refine map_nonneg fun x ↦ ?_
  by_cases hx : x = 0
  · rw [hx,inner_zero_left]
  exact (h x hx).le

variable [FiniteDimensional ℂ E]

def Strict.inverse (h : Strict T) : E →ₗ[ℂ] E :=
  (LinearEquiv.ofInjectiveEndo T h.injective).symm.toLinearMap

theorem Strict.left (h : Strict T) (x : E) : h.inverse (T x) = x :=
  (LinearEquiv.ofInjectiveEndo T h.injective).symm_apply_apply x

theorem Strict.right (h : Strict T) (x : E) : T (h.inverse x) = x :=
  (LinearEquiv.ofInjectiveEndo T h.injective).apply_symm_apply x

theorem Strict.inverse_positive (h : Strict T) (x : E) : 0 ≤ ⟪h.inverse x,x⟫_ℂ :=
  by
    have ht := h.nonneg.inner_nonneg_right (h.inverse x)
    rwa [h.right] at ht

theorem Strict.cauchy (h : Strict T) (x y : E) :
    ‖⟪x,y⟫_ℂ‖ ^ 2 ≤ (⟪h.inverse x,x⟫_ℂ).re * (⟪y,T y⟫_ℂ).re := by
  have he := map_cauchy h.nonneg (h.inverse x) y
  rwa [h.right] at he

end ANNS.ChapterIII.L2Existence
