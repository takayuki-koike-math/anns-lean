module

public import ANNS.ChapterI.RestrictedCircleCovering
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # ANNS I.7.6: power coverings and their induced homomorphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function unitInterval CategoryTheory

namespace ANNS.AlgebraicTopology

theorem circleCover_int (n : ℤ) : circleCover (n : ℝ) = 1 :=
  Circle.exp_two_pi_mul_int n

/-- The explicit loop of winding number n, as in Appendix I.7.5. -/
def integerLoop (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := circleCover ((n : ℝ) * (t : ℝ))
  source' := by simp [circleCover_zero]
  target' := by simp [circleCover_int]
  continuous_toFun := circleCover_covering.continuous.comp (by fun_prop)

theorem winding_integerLoop (n : ℤ) : winding (loopClass (integerLoop n)) = n := by
  apply winding_eq_of_lift (integerLoop n) ⟨fun t ↦ (n : ℝ) * (t : ℝ), by fun_prop⟩ n
  · rfl
  · simp
  · simp

theorem circleCover_mul_nat (n : ℕ) (x : ℝ) :
    circleCover ((n : ℝ) * x) = circleCover x ^ n := by
  unfold circleCover
  rw [← Circle.exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

/-- The actual n-th power map of the complex unit circle. -/
def circlePower (n : ℕ) : C(Circle, Circle) := ⟨fun z ↦ z ^ n, continuous_pow n⟩

theorem circlePower_one (n : ℕ) : circlePower n 1 = 1 := one_pow n

theorem circlePower_covering (n : ℕ) [NeZero n] : IsCoveringMap (circlePower n) :=
  (Circle.isQuotientCoveringMap_npow n).isCoveringMap

theorem circlePower_surjective (n : ℕ) [NeZero n] : Surjective (circlePower n) :=
  (Circle.isQuotientCoveringMap_npow n).surjective

/-- The induced map with the target basepoint identified with 1. -/
def powerInduced (n : ℕ) : Pi1 Circle 1 →* Pi1 Circle 1 :=
  (FundamentalGroup.mapOfEq (circlePower n) (circlePower_one n)).op

/-- Apply the power map to a based loop. -/
def powerLoop (n : ℕ) (γ : Path (1 : Circle) 1) : Path (1 : Circle) 1 where
  toFun t := γ t ^ n
  source' := by rw [γ.source, one_pow]
  target' := by rw [γ.target, one_pow]
  continuous_toFun := γ.continuous.pow n

theorem powerInduced_loopClass (n : ℕ) (γ : Path (1 : Circle) 1) :
    powerInduced n (loopClass γ) = loopClass (powerLoop n γ) := by
  apply MulOpposite.unop_injective
  change FundamentalGroup.mapOfEq (circlePower n) (circlePower_one n)
    (FundamentalGroup.fromPath ⟦γ⟧) = FundamentalGroup.fromPath ⟦powerLoop n γ⟧
  rw [FundamentalGroup.mapOfEq_apply]
  apply End.ext
  change ⟦((γ.map (circlePower n).continuous).cast
    (circlePower_one n).symm (circlePower_one n).symm)⟧ = _
  congr 1

theorem powerLoop_integerLoop (n : ℕ) (m : ℤ) :
    powerLoop n (integerLoop m) = integerLoop ((n : ℤ) * m) := by
  apply Path.ext
  funext t
  change circleCover ((m : ℝ) * (t : ℝ)) ^ n = circleCover (((n : ℤ) * m : ℤ) * (t : ℝ))
  rw [← circleCover_mul_nat]
  congr 1
  push_cast
  ring

/-- I.7.6: the power covering induces multiplication by n under winding number. -/
theorem winding_powerInduced (n : ℕ) (a : Pi1 Circle 1) :
    winding (powerInduced n a) = (n : ℤ) * winding a := by
  have he : a = loopClass (integerLoop (winding a)) :=
    winding_bijective.1 (winding_integerLoop (winding a)).symm
  calc
    winding (powerInduced n a) =
        winding (powerInduced n (loopClass (integerLoop (winding a)))) :=
      congrArg (fun b ↦ winding (powerInduced n b)) he
    _ = (n : ℤ) * winding a := by
      rw [powerInduced_loopClass, powerLoop_integerLoop, winding_integerLoop]

/-- The image subgroup in integer coordinates is exactly nZ. -/
theorem winding_range_powerInduced (n : ℕ) :
    Set.range (fun a : Pi1 Circle 1 ↦ winding (powerInduced n a)) =
      Set.range (fun m : ℤ ↦ (n : ℤ) * m) := by
  ext z
  simp only [Set.mem_range, winding_powerInduced]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨winding a, rfl⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := winding_bijective.2 m
    exact ⟨a, by rw [ha]⟩

end ANNS.AlgebraicTopology
