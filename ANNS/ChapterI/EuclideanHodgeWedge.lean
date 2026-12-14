module

public import ANNS.ChapterI.EuclideanHodgeCoefficients
public import ANNS.ChapterI.ExteriorProductOne

/-! # The Euclidean Hodge star satisfies the original wedge characterization

This connects the determinant/contraction construction with the existing
shuffle exterior product. In ANNS's left-wedge convention the coefficient is
the standard Euclidean pairing, without an additional degree-dependent sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set

namespace ANNS.EuclideanHodge
open BoxFormStokes ScalarExteriorProduct

variable (n : ℕ)

theorem wedge_starOne_coefficient (a b : Model n [⋀^Fin 1]→L[ℝ] ℂ) :
    wedge (starOne n a) b (frame n)=∑ i,oneCoefficient n i a*oneCoefficient n i b := by
  rw [wedge_one_apply]
  have h (i : Fin (n+1)) :
      ((-1 : ℤ)^i.val) • (oneToLinear b (frame n i)*starOne n a (i.removeNth (frame n)))=
        ((-1 : ℤ)^n) • (oneCoefficient n i a*oneCoefficient n i b) := by
    change ((-1 : ℤ)^i.val) • (oneCoefficient n i b*starOne n a (i.removeNth (frame n)))=_
    calc ((-1 : ℤ)^i.val) • (oneCoefficient n i b*starOne n a (i.removeNth (frame n)))=
        oneCoefficient n i b*faceCoefficient n i (starOne n a) := by
          change ((-1 : ℤ)^i.val) • (oneCoefficient n i b*starOne n a (i.removeNth (frame n)))=
            oneCoefficient n i b*(((-1 : ℤ)^i.val) • starOne n a (i.removeNth (frame n)))
          simp only [zsmul_eq_mul]
          ring
      _ = oneCoefficient n i b*(((-1 : ℤ)^n) • oneCoefficient n i a) := by
          rw [starOne_faceCoefficient]
      _ = ((-1 : ℤ)^n) • (oneCoefficient n i a*oneCoefficient n i b) := by
          simp only [zsmul_eq_mul]
          ring
  simp_rw [h]
  rw [← Finset.smul_sum,smul_smul]
  simp [← mul_pow]

theorem topForm_ext {a b : Model n [⋀^Fin (n+1)]→L[ℝ] ℂ}
    (h : a (frame n)=b (frame n)) : a=b := by
  have he : frame n=Pi.basisFun ℝ (Fin (n+1)) := by
    ext i j
    simp [frame,Pi.basisFun_apply]
  rw [he] at h
  ext v
  change a.toAlternatingMap v=b.toAlternatingMap v
  rw [OrientedTopForm.eq_det_smulRight (Pi.basisFun ℝ (Fin (n+1))) a.toAlternatingMap,
    OrientedTopForm.eq_det_smulRight (Pi.basisFun ℝ (Fin (n+1))) b.toAlternatingMap]
  change (Pi.basisFun ℝ (Fin (n+1))).det v • a (Pi.basisFun ℝ (Fin (n+1)))=
    (Pi.basisFun ℝ (Fin (n+1))).det v • b (Pi.basisFun ℝ (Fin (n+1)))
  rw [h]

theorem wedge_starOne (a b : Model n [⋀^Fin 1]→L[ℝ] ℂ) :
    wedge (starOne n a) b=(∑ i,oneCoefficient n i a*oneCoefficient n i b) • volumeForm n := by
  apply topForm_ext n
  rw [wedge_starOne_coefficient,ContinuousAlternatingMap.smul_apply,volumeForm_frame]
  simp

def conjugateOne (b : Model n [⋀^Fin 1]→L[ℝ] ℂ) : Model n [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap b

theorem wedge_starOne_hermitian (a b : Model n [⋀^Fin 1]→L[ℝ] ℂ) :
    wedge (starOne n a) (conjugateOne n b)=
      (∑ i,oneCoefficient n i a*starRingEnd ℂ (oneCoefficient n i b)) • volumeForm n :=
  wedge_starOne n a (conjugateOne n b)

end ANNS.EuclideanHodge
