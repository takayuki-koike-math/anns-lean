module

public import ANNS.ChapterIII.DolbeaultCoefficients

/-! # ANNS III.2.17. The kernel in bidegree (p,0) for arbitrary p in a coordinate domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Positivity

theorem eval_read (v : Local U) (J : Index p n) (K : Index q n) (x : H n) :
    (readCoeff J K v).val x = (exteriorBasis n).coord (code J K) (evaluate U x v) :=
  sample_component (evalScalar U x) ((exteriorBasis n).coord (code J K)) v

theorem zero_iff_coeff {v : Local U} (hv : v ∈ forms (Scalar U) n p 0) :
    onForms U .anti v = 0 ↔
      ∀ J : Index p n, AnalyticOnNhd ℂ (readCoeff J (emptyIndex n) v).val U := by
  constructor
  · intro h J
    apply (annihilates_iff _).mp
    intro i
    have h0 := (coefficient_anti hv J i).symm
    rw [h,map_zero,smul_eq_zero] at h0
    exact h0.resolve_left (by simp)
  · intro h
    rw [coordinate_formula hv]
    refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun K _ ↦
      Finset.sum_eq_zero fun i _ ↦ ?_
    rw [empty_unique K,(annihilates_iff _).mpr (h J) i,zero_tmul]

def AnalyticValues (v : Local U) : Prop :=
  ∀ d : Alg n →ₗ[ℂ] ℂ, AnalyticOnNhd ℂ (fun x ↦ d (evaluate U x v)) U

theorem zero_iff_analytic {v : Local U} (hv : v ∈ forms (Scalar U) n p 0) :
    onForms U .anti v = 0 ↔ AnalyticValues v := by
  rw [zero_iff_coeff hv]
  constructor
  · intro h d x hx
    have he (y : H n) : d (evaluate U y v) =
        ∑ J : Index p n, ∑ K : Index 0 n, (readCoeff J K v).val y * d (monomial J K) := by
      have t := congrArg (fun w ↦ d (evaluate U y w)) (formula_93 hv).symm
      simpa only [map_sum,evaluate_basic,map_smul,smul_eq_mul] using t
    simp_rw [he]
    exact Finset.analyticAt_fun_sum _ fun J _ ↦ Finset.analyticAt_fun_sum _
      fun K _ ↦ by rw [empty_unique K]; exact (h J x hx).mul analyticAt_const
  · intro h J
    rw [show (readCoeff J (emptyIndex n) v).val =
        (fun x ↦ (exteriorBasis n).coord (code J (emptyIndex n)) (evaluate U x v)) from
          funext (eval_read v J _)]
    exact h _

end ANNS.ChapterIII.Bidegree.WithFrame
