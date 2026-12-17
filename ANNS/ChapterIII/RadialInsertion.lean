module

public import ANNS.ChapterIII.ClosedScalars
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! # ANNS III.2.22. Contraction of the exterior algebra and the degree operator -/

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

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

def covector (i : Fin (n+n)) : Alg n := ι ℂ (OneOne.e i)

def insertAt (i : Fin (n+n)) : Module.End ℂ (Alg n) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Letters n))) (LinearMap.proj i)

theorem insert_mul (i : Fin (n+n)) (v : Letters n) (a : Alg n) :
    insertAt i (ι ℂ v * a) = v i • a - ι ℂ v * insertAt i a :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (Letters n))) _ v a

theorem insert_one (i : Fin (n+n)) : insertAt i 1 = 0 :=
  CliffordAlgebra.contractLeft_one (0 : QuadraticForm ℂ (Letters n)) _

theorem euler_step (v : Letters n) (a : Alg n) :
    ∑ i, covector i * insertAt i (ι ℂ v * a) =
      ι ℂ v * a + ι ℂ v * ∑ i, covector i * insertAt i a := by
  have he : ∑ i, v i • covector i = ι ℂ v := by
    simp only [covector,← map_smul,← map_sum]
    exact congrArg (ι ℂ) (NormalCoordinates.coordinates_sum v)
  have hs (i : Fin (n+n)) : covector i * ι ℂ v = -(ι ℂ v * covector i) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  simp only [insert_mul,mul_sub,mul_smul_comm,← mul_assoc,hs,neg_mul,sub_neg_eq_add,
    Finset.sum_add_distrib]
  simp only [← smul_mul_assoc,mul_assoc,← Finset.sum_mul,← Finset.mul_sum,he]

theorem euler_word (v : Fin k → Letters n) :
    ∑ i, covector i * insertAt i (ιMulti ℂ k v) = (k : ℂ) • ιMulti ℂ k v := by
  induction k with
  | zero => simp [ιMulti_zero_apply,insert_one]
  | succ k ih =>
    rw [ιMulti_succ_apply,euler_step,ih,mul_smul_comm,Nat.cast_succ,add_smul,one_smul,add_comm]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
