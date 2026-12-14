module

public import ANNS.ChapterI.SimplexOrientedStokes

/-! # The actual oriented simplex boundary as a sum of face currents -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff

namespace ANNS.SimplexFormStokes
open SimplexCurrents BoxFormStokes

def faceIntegral (n : ℕ) (j : Fin (n+2)) (η : Model n → Form n) : ℂ :=
  ∫ y in simplex n,η (face n j y) (fun k ↦ fderiv ℝ (face n j) y (Pi.single k 1))

theorem faceIntegral_zero (n : ℕ) (η : Model n → Form n) :
    faceIntegral n 0 η=∫ y in simplex n,η (slantedFace n y) (fun k ↦ slantedLinear n (Pi.single k 1)) := by
  simp only [faceIntegral,face,Fin.cases_zero,slantedFace_fderiv]

theorem faceIntegral_succ (n : ℕ) (i : Fin (n+1)) (η : Model n → Form n) :
    faceIntegral n i.succ η=∫ y in simplex n,η (i.insertNth 0 y) (i.removeNth (frame n)) := by
  unfold faceIntegral
  apply setIntegral_congr_fun (simplex_isCompact n).measurableSet
  intro y _
  dsimp only [face,Fin.cases_succ]
  apply congrArg (η (i.insertNth 0 y))
  funext k
  rw [faceMap_fderiv,faceLinear_frame]
  rfl

theorem signed_faceIntegral_succ (n : ℕ) (i : Fin (n+1)) (η : Model n → Form n) :
    ((-1 : ℤ)^i.succ.val) • faceIntegral n i.succ η=
      -(∫ y in simplex n,faceCoefficient n i (η (i.insertNth 0 y))) := by
  rw [faceIntegral_succ]
  change ((-1 : ℤ)^i.succ.val) • (∫ y in simplex n,η (i.insertNth 0 y) (i.removeNth (frame n)))=
    -(∫ y in simplex n,((-1 : ℤ)^i.val) • η (i.insertNth 0 y) (i.removeNth (frame n)))
  simp only [zsmul_eq_mul,
    integral_const_mul,Fin.val_succ,pow_succ,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

theorem orientedBoundaryIntegral_eq_faces (n : ℕ) (η : Model n → Form n) :
    orientedBoundaryIntegral n η=∑ j : Fin (n+2),((-1 : ℤ)^j.val) • faceIntegral n j η := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,faceIntegral_zero,signed_faceIntegral_succ,
    Finset.sum_neg_distrib]
  rfl

def boundaryCurrent (n : ℕ) : StrongDual ℂ (ExteriorDerivative.Tests (Model n) ℂ n ⊤) :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • SimplexCurrents.current (face n j) ((face_smooth n j).of_le (by simp))

theorem boundaryCurrent_apply (n : ℕ) (η : ExteriorDerivative.Tests (Model n) ℂ n ⊤) :
    boundaryCurrent n η=orientedBoundaryIntegral n η := by
  rw [orientedBoundaryIntegral_eq_faces]
  simp only [boundaryCurrent,sum_apply,smul_apply,SimplexCurrents.current_apply,faceIntegral]

def simplexCurrent (n : ℕ) : StrongDual ℂ (ExteriorDerivative.Tests (Model n) ℂ (n+1) ⊤) :=
  SimplexCurrents.current id contDiff_id

theorem simplexCurrent_apply (n : ℕ) (η : ExteriorDerivative.Tests (Model n) ℂ (n+1) ⊤) :
    simplexCurrent n η=∫ x in simplex (n+1),η x (frame n) := by
  rw [simplexCurrent,SimplexCurrents.current_apply]
  simp only [fderiv_id,ContinuousLinearMap.id_apply,id_eq]
  rfl

theorem current_stokes (n q : ℕ) :
    ExteriorDerivative.currentD (Model n) ℂ n q ⊤ (simplexCurrent n)=
      ((-1 : ℂ)^(q+1)) • boundaryCurrent n := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ExteriorDerivative.currentD_apply,simplexCurrent_apply]
  simp only [ExteriorDerivative.testD_apply,smul_apply,smul_eq_mul]
  rw [stokes_oriented_global n η η.contDiff,boundaryCurrent_apply]

end ANNS.SimplexFormStokes
