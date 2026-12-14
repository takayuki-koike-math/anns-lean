module

public import ANNS.ChapterI.CirclePowerCovering

/-! # The degree of the power covering, ANNS I.7.6 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.AlgebraicTopology

/-- The fiber over 1 is the actual group of complex n-th roots of unity. -/
def powerOneFiberEquivRoots (n : ℕ) [NeZero n] :
    {z : Circle // z ^ n = 1} ≃ rootsOfUnity n ℂ where
  toFun z := rootsOfUnity.mkOfPowEq (z.val : ℂ) (by
    simpa using congrArg (fun a : Circle ↦ (a : ℂ)) z.property)
  invFun r := ⟨⟨(r.val : ℂ), mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_mem_rootsOfUnity r.property)⟩, by
      apply Circle.ext
      simpa using (mem_rootsOfUnity' n r.val).mp r.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Circle.ext
    rfl
  right_inv r := by
    apply rootsOfUnity.coe_injective
    rfl

/-- Translation identifies any power-map fiber with the fiber at 1. -/
def powerFiberEquivOne (n : ℕ) (a : Circle) :
    {z : Circle // z ^ n = a ^ n} ≃ {z : Circle // z ^ n = 1} where
  toFun z := ⟨z.val / a, by rw [div_pow, z.property]; exact div_self' _⟩
  invFun z := ⟨z.val * a, by rw [mul_pow, z.property, one_mul]⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

/-- I.7.6: every fiber has exactly n points, so the covering has degree n. -/
theorem circlePower_degree (n : ℕ) [NeZero n] (y : Circle) :
    Nat.card {z : Circle // z ^ n = y} = n := by
  obtain ⟨a, ha⟩ := circlePower_surjective n y
  change a ^ n = y at ha
  rw [← ha]
  calc
    Nat.card {z : Circle // z ^ n = a ^ n} = Nat.card (rootsOfUnity n ℂ) :=
      Nat.card_congr ((powerFiberEquivOne n a).trans (powerOneFiberEquivRoots n))
    _ = n := Complex.card_rootsOfUnity n

end ANNS.AlgebraicTopology
