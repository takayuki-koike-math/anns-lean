module

public import ANNS.ChapterIII.ConformalDivergence

/-! # ANNS III.2.76. The conformal inner product on real four-space, with bounded unit balls in the original topology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

open Bundle Bornology
open scoped Manifold Bundle

abbrev Eucl := EuclideanSpace ℝ (Fin 4)

def toReal : Eucl ≃L[ℝ] R4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)

def euclidean : R4 →L[ℝ] R4 →L[ℝ] ℝ :=
  toReal.arrowCongr (toReal.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (innerSL ℝ)

def productAt (x : R4) : R4 →L[ℝ] R4 →L[ℝ] ℝ := factor x • euclidean

theorem product_apply (x v w : R4) :
    productAt x v w = factor x * inner ℝ (toReal.symm v) (toReal.symm w) := rfl

theorem product_positive (x v : R4) (hv : v ≠ 0) : 0 < productAt x v v :=
  mul_pos (factor_pos x) (real_inner_self_pos.mpr (toReal.symm.map_ne_zero_iff.mpr hv))

theorem product_symm (x v w : R4) : productAt x v w = productAt x w v :=
  congrArg (factor x * ·) (real_inner_comm (toReal.symm w) (toReal.symm v))

theorem product_bounded (x : R4) : IsVonNBounded ℝ {v | productAt x v v < 1} := by
  let R := Real.sqrt (factor x)⁻¹
  have hR : R^2 = (factor x)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (factor_pos x).le)
  have hk := (NormedSpace.isVonNBounded_ball ℝ Eucl R).image toReal.toContinuousLinearMap
  apply hk.subset
  intro v hv
  refine ⟨toReal.symm v,?_,toReal.apply_symm_apply v⟩
  rw [mem_ball,dist_zero_right]
  have h : factor x * ‖toReal.symm v‖^2 < 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hv
  have he := (lt_inv_mul_iff₀ (factor_pos x)).mpr h
  rw [mul_one] at he
  nlinarith [show 0 ≤ R from Real.sqrt_nonneg _,norm_nonneg (toReal.symm v)]

theorem scalar_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    ContDiff ℝ ∞ (fun x : R4 ↦ factor x • v) :=
  factor_smooth.smul contDiff_const

theorem product_smooth : ContDiff ℝ ∞ productAt :=
  scalar_smooth (F := R4 →L[ℝ] R4 →L[ℝ] ℝ) euclidean

theorem product_basis (x : R4) (i j : Fin 4) :
    productAt x (Pi.basisFun ℝ (Fin 4) i) (Pi.basisFun ℝ (Fin 4) j) = gram x i j := by
  rw [product_apply,gram,Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [PiLp.inner_apply]
  change ∑ k, inner ℝ (Pi.basisFun ℝ (Fin 4) i k) (Pi.basisFun ℝ (Fin 4) j k) = _
  simp [RCLike.inner_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]

end ANNS.ChapterIII.Pluriharmonic.Metrics
