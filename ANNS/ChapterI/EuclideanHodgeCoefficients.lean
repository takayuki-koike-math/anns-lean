module

public import ANNS.ChapterI.BoxFormStokes
public import ANNS.ChapterI.ScalarExteriorProduct
public import ANNS.ChapterI.OrientedTopFormIntegral
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # Euclidean Hodge coefficients in degrees one and top

The complex volume form is the determinant of the standard real basis.
Contraction of this actual alternating form constructs the Hodge star on
one-forms, with ANNS's left-wedge sign convention. The omitted-coordinate
coefficients are proved, including their signs, rather than supplied as inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set

namespace ANNS.EuclideanHodge
open BoxFormStokes

variable (n : ℕ)

def volumeForm : Model n [⋀^Fin (n+1)]→L[ℝ] ℂ where
  toAlternatingMap := (Pi.basisFun ℝ (Fin (n+1))).det.smulRight (1 : ℂ)
  cont := by
    change Continuous (fun v : Fin (n+1) → Model n ↦
      (Pi.basisFun ℝ (Fin (n+1))).det v • (1 : ℂ))
    have hd : Continuous (fun v : Fin (n+1) → Model n ↦
        (Pi.basisFun ℝ (Fin (n+1))).det v) := by
      simp only [Pi.basisFun_det_apply]
      apply Continuous.matrix_det
      fun_prop
    exact hd.smul continuous_const

theorem volumeForm_frame : volumeForm n (frame n)=1 := by
  change (Pi.basisFun ℝ (Fin (n+1))).det (frame n) • (1 : ℂ)=1
  have he : frame n=Pi.basisFun ℝ (Fin (n+1)) := by
    ext i j
    simp [frame,Pi.basisFun_apply]
  rw [he]
  rw [Module.Basis.det_self,one_smul]

def cofactor (i : Fin (n+1)) : Form n := (volumeForm n).curryLeft (frame n i)

theorem cofactor_same (i : Fin (n+1)) :
    cofactor n i (i.removeNth (frame n))=((-1 : ℤ)^i.val) • (1 : ℂ) := by
  change (volumeForm n).toAlternatingMap (Matrix.vecCons (frame n i) (i.removeNth (frame n)))=_
  rw [← AlternatingMap.neg_one_pow_smul_map_insertNth (volumeForm n).toAlternatingMap i]
  simp only [Fin.insertNth_self_removeNth]
  rw [show (volumeForm n).toAlternatingMap (frame n)=1 from volumeForm_frame n]

theorem cofactor_other (i j : Fin (n+1)) (h : j ≠ i) :
    cofactor n j (i.removeNth (frame n))=0 := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
  apply (volumeForm n).map_eq_zero_of_eq
    (Matrix.vecCons (frame n j) (i.removeNth (frame n))) (i := 0) (j := k.succ)
  · simp [Fin.removeNth,hk]
  · exact (Fin.succ_ne_zero k).symm

theorem faceCoefficient_cofactor (i j : Fin (n+1)) :
    faceCoefficient n i (cofactor n j)=if j=i then 1 else 0 := by
  classical
  by_cases h : j=i
  · subst j
    change ((-1 : ℤ)^i.val) • cofactor n i (i.removeNth (frame n))=_
    rw [cofactor_same,smul_smul]
    simp [← mul_pow]
  · change ((-1 : ℤ)^i.val) • cofactor n j (i.removeNth (frame n))=_
    rw [cofactor_other n i j h]
    simp [h]

def oneCoefficient (i : Fin (n+1)) :
    (Model n [⋀^Fin 1]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  ExteriorPairing.evaluate (fun _ ↦ frame n i)

def starOne : (Model n [⋀^Fin 1]→L[ℝ] ℂ) →L[ℂ] Form n :=
  ((-1 : ℤ)^n) • ∑ j : Fin (n+1),(oneCoefficient n j).smulRight (cofactor n j)

theorem starOne_faceCoefficient (a : Model n [⋀^Fin 1]→L[ℝ] ℂ) (i : Fin (n+1)) :
    faceCoefficient n i (starOne n a)=((-1 : ℤ)^n) • oneCoefficient n i a := by
  classical
  simp [starOne,map_zsmul,map_sum,faceCoefficient_cofactor]

def starTop : (Model n [⋀^Fin (n+1)]→L[ℝ] ℂ) →L[ℝ]
    (Model n [⋀^Fin 0]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Model n) ℂ (Fin 0)).toContinuousLinearMap.comp
    ((ExteriorPairing.evaluate (frame n)).restrictScalars ℝ)

theorem starTop_apply (a : Model n [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin 0 → Model n) :
    starTop n a v=a (frame n) := rfl

end ANNS.EuclideanHodge
