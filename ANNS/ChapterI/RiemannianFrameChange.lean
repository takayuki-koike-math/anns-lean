module

public import ANNS.ChapterI.RiemannianGramDensity

/-! # The Gram density transforms by the absolute frame determinant

This proves the matrix transformation from actual inner products and actual
linear maps, rather than assuming a Gram-matrix change rule.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Matrix
open scoped Classical

namespace ANNS.RiemannianDensity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def coordinateMatrix (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ J (Pi.basisFun ℝ (Fin n) j) i

theorem map_basis_expansion (L : (Fin n → ℝ) →L[ℝ] H) (v : Fin n → ℝ) :
    L v=∑ i : Fin n,v i • L (Pi.basisFun ℝ (Fin n) i) := by
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  exact ((Pi.basisFun ℝ (Fin n)).sum_repr v).symm

theorem gram_comp (L : (Fin n → ℝ) →L[ℝ] H) (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Matrix.gram ℝ (fun a ↦ L (J (Pi.basisFun ℝ (Fin n) a)))=
      (coordinateMatrix J).transpose * Matrix.gram ℝ (fun a ↦ L (Pi.basisFun ℝ (Fin n) a)) *
        coordinateMatrix J := by
  ext a b
  rw [Matrix.gram_apply,map_basis_expansion L (J (Pi.basisFun ℝ (Fin n) a)),
    map_basis_expansion L (J (Pi.basisFun ℝ (Fin n) b))]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.gram_apply,coordinateMatrix,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem density_comp (L : (Fin n → ℝ) →L[ℝ] H) (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    Real.sqrt (Matrix.gram ℝ (fun a ↦ L (J (Pi.basisFun ℝ (Fin n) a)))).det=
      |(coordinateMatrix J).det| * Real.sqrt (Matrix.gram ℝ (fun a ↦ L (Pi.basisFun ℝ (Fin n) a))).det := by
  rw [gram_comp,sqrt_det_pullback]

theorem density_equiv_change (u v : (Fin n → ℝ) ≃L[ℝ] H) :
    Real.sqrt (Matrix.gram ℝ (fun a ↦ u (Pi.basisFun ℝ (Fin n) a))).det=
      |(coordinateMatrix (v.symm.toContinuousLinearMap.comp u.toContinuousLinearMap)).det| *
        Real.sqrt (Matrix.gram ℝ (fun a ↦ v (Pi.basisFun ℝ (Fin n) a))).det := by
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
      density_comp v.toContinuousLinearMap (v.symm.toContinuousLinearMap.comp u.toContinuousLinearMap)

end ANNS.RiemannianDensity
