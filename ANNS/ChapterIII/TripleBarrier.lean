module

public import ANNS.ChapterIII.TripleImmersion

/-! # ANNS III.2.92. A nonnegative potential, homogeneous of degree one and strict away from the three lines. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

def barrier (x : H 2) : ℝ := ∑ i, √(√‖quartic x i‖)

theorem barrier_nonneg (x : H 2) : 0 ≤ barrier x :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem barrier_vanish (hx : poly x = 0) : barrier x = 0 := by
  simp [barrier,quartic,hx]

theorem barrier_cont : Continuous barrier := by
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp (continuous_iff_continuousAt.mpr
    fun y ↦ (quartic_analytic y).continuousAt)).norm.sqrt.sqrt)

theorem fourth (a b : ℝ) (ha : 0 ≤ a) : √(√(a^4*b)) = a*√(√b) := by
  rw [show a^4 = (a^2)^2 by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

theorem barrier_smul (a : ℂ) (x : H 2) : barrier (a • x) = ‖a‖ * barrier x := by
  unfold barrier
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quartic_smul,Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,
    fourth _ _ (norm_nonneg _)]

theorem strict_off (hx : poly x ≠ 0) : StrictAt (Plane.ofReal barrier) x := by
  obtain ⟨G,hg,hi,he⟩ := immersion hx
  refine ((strict_square univ _ (mem_univ (G x))).pull hg hi).congr ?_
  filter_upwards [he] with y hy
  change (↑(FubiniStudy.sq (G y)) : WithBot ℝ) = ↑(barrier y)
  unfold FubiniStudy.sq barrier
  rw [← hy]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖G y i‖ ^ 2 = √(√‖G y i ^ 8‖)
  rw [norm_pow,show ‖G y i‖ ^ 8 = ((‖G y i‖^2)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
