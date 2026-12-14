module

public import ANNS.ChapterI.CirclePowerCovering
public import ANNS.ChapterI.TorusLattice
public import Mathlib.GroupTheory.OrderOfElement

/-! # The stabilizers in the flat circle example, ANNS I.7.29

These are the algebraic orbit computations for the stated monodromy.
Identification of the suspension's connected components with these orbits
is a separate topological step, not an assumption of this file.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.AlgebraicTopology

theorem circleCover_pow_eq_one_iff (θ : ℝ) (n : ℕ) :
    circleCover θ ^ n = 1 ↔ ∃ m : ℤ,(n : ℝ) * θ = m := by
  rw [← circleCover_mul_nat,← circleCover_zero,circleCover_eq_iff]
  simp

/-- Rational angles are exactly the rotations of finite order. -/
theorem circleCover_finite_order_iff (θ : ℝ) :
    IsOfFinOrder (circleCover θ) ↔ ∃ q : ℚ,θ = q := by
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n,hn,hpow⟩
    obtain ⟨m,hm⟩ := (circleCover_pow_eq_one_iff θ n).mp hpow
    refine ⟨(m : ℚ) / n,?_⟩
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mpr
    simpa [mul_comm] using hm
  · rintro ⟨q,rfl⟩
    refine ⟨q.den,q.pos,(circleCover_pow_eq_one_iff _ _).mpr ⟨q.num,?_⟩⟩
    rw [Rat.cast_def]
    field_simp

theorem rotation_fixed_iff (t : Circle) (z : ℂ) (m : ℤ) :
    ((t ^ m : Circle) : ℂ) * z = z ↔ z = 0 ∨ t ^ m = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [or_iff_right hz]
    constructor
    · intro h
      apply Subtype.ext
      change ((t ^ m : Circle) : ℂ) = 1
      exact mul_right_cancel₀ hz (h.trans (one_mul z).symm)
    · intro h
      simp [h]

/-- The nonzero fiber has stabilizer exactly `(orderOf t)Z` (zero for infinite order). -/
theorem rotation_stabilizer (t : Circle) {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ((t ^ m : Circle) : ℂ) * z = z ↔ (orderOf t : ℤ) ∣ m := by
  rw [rotation_fixed_iff,or_iff_right hz,orderOf_dvd_iff_zpow_eq_one]

theorem rotation_orbit_injective (t : Circle) (ht : ¬ IsOfFinOrder t)
    {z : ℂ} (hz : z ≠ 0) :
    Injective (fun m : ℤ ↦ ((t ^ m : Circle) : ℂ) * z) := by
  intro m n h
  have he : t ^ m = t ^ n := Subtype.ext (mul_right_cancel₀ hz h)
  have he' := (zpow_eq_zpow_iff_modEq).mp he
  simpa [orderOf_eq_zero ht] using he'

theorem rotation_zero_orbit (t : Circle) :
    range (fun m : ℤ ↦ ((t ^ m : Circle) : ℂ) * (0 : ℂ)) = {0} := by
  ext z
  simp

end ANNS.AlgebraicTopology
