module

public import ANNS.ChapterIII.WedgeAdjoint
public import ANNS.ChapterIII.EvaluateDdc
public import ANNS.ChapterIII.SmoothExterior

/-! # ANNS III.2.20. Conjugation of a general (1,1) form evaluated on real vectors. -/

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

open NormalCoordinates ComplexGeometry.Fundamental

theorem recover11 {v : Alg n} (hv : ofType 1 1 v) : ppForm singleRow (read v) = v := by
  have e := congrArg (TensorProduct.lid ℂ (Alg n)) (formula_93 hv)
  simp only [map_sum,lid_tmul,readCoeff_apply,smul_eq_mul,mul_one,one_smul] at e
  rw [← Equiv.sum_comp (singleIndex n)] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (singleIndex n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← selector_single,← selector_single,pair_selector,ComplexGeometry.Fundamental.read,Matrix.of_apply,smul_smul,
    mul_assoc]
  simp

theorem real_omega (A : OneOne.Mat n) (v w : H n) :
    OneOne.omega Aᴴ (realIn v) (realIn w) = conj (OneOne.omega A (realIn v) (realIn w)) := by
  have he (v : H n) (i : Fin n) : conj v i = conj (v i) := rfl
  simp only [formula_95,dz_realIn,dzBar_realIn,map_mul,map_sub,map_sum,conj_I,conjTranspose_apply,
    Complex.star_def,he,starRingEnd_self_apply]
  rw [Finset.sum_comm,neg_mul,← mul_neg]
  congr 1
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem realize11_bar {v : Alg n} (hv : ofType 1 1 v) (u w : H n) :
    realize11 (barAlg n v) ![u,w] = conj (realize11 v ![u,w]) := by
  rw [← recover11 hv,bar_ppForm,realize11_apply,realize11_apply]
  exact real_omega _ _ _

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
