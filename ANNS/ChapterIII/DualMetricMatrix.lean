module

public import ANNS.ChapterIII.StarBidegree
public import ANNS.ChapterIII.NormalizeMetric
public import ANNS.ChapterIII.MetricExteriorAgreement

/-! # ANNS III.2.105. The inverse co-metric and the volume factor for the row convention (95) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

variable {A B J : Mat n}

theorem adjoint_product (e : pull A B = 1) : B * Bᴴ = (Aᵀ)⁻¹ := by
  have h := congrArg Matrix.transpose e
  rw [pull,transpose_transpose,transpose_one] at h
  have h' : B * Bᴴ * Aᵀ = 1 := by
    rw [Matrix.mul_assoc,mul_eq_one_comm,h]
  exact (Matrix.inv_eq_left_inv h').symm

theorem det_pull (A B : Mat n) :
    (pull A B).det = (normSq B.det : ℂ) * A.det := by
  rw [pull,det_transpose,det_mul,det_mul,det_transpose,det_conjTranspose,
    star_def,← Complex.mul_conj]
  ring

theorem det_normal (e : pull A B = 1) : (normSq B.det : ℂ) * A.det = 1 := by
  rw [← det_pull,e,det_one]

theorem back_injective (h : IsUnit J) : Function.Injective (back J) := by
  intro v w he
  have hu := congrArg (back J⁻¹) he
  rwa [back_mul,back_mul,Matrix.mul_nonsing_inv J ((isUnit_iff_isUnit_det _).mp h),
    back_one,back_one] at hu

theorem back_surjective (h : IsUnit J) : Function.Surjective (back J) := by
  intro v
  refine ⟨back J⁻¹ v,?_⟩
  rw [back_mul,Matrix.nonsing_inv_mul J ((isUnit_iff_isUnit_det _).mp h),back_one]

end ANNS.ChapterIII.Bidegree.FiberHodge
