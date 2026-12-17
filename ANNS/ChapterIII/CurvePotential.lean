module

public import ANNS.ChapterIII.ThreeCoefficients
public import ANNS.ChapterIII.DdcForms

/-! # ANNS III.2.23. The fundamental form is ddᶜ log(1 + |z|²) on the affine chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

def logSection (U : Opens (H n)) : Scalar U :=
  ofSmooth (fun z ↦ (potential 1 z : ℂ)) (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((potential_smooth 1).mono fun _ _ ↦ radial_pos _))

theorem logSection_eq (hx : x ∈ U) :
    (logSection U).val =ᶠ[𝓝 x] fun z ↦ (potential 1 z : ℂ) := by
  unfold logSection
  exact ofSmooth_eq _ _ hx

theorem ddc_logSection (hx : x ∈ U) :
    evaluate U x (d (direction U) (dc (direction U) (logSection U ⊗ₜ[ℂ] 1))) =
      (scale : ℂ) • ppForm singleRow (curvature 1 x) := by
  rw [ddc_evaluate _ hx,hessian_congr (logSection_eq hx),scale,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rfl

theorem curvature_one (z : H 1) : curvature 1 z = matrixOne (1 / radial 1 z ^ 2) := by
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0,curvature_curve (radial_pos _)]
  simp [matrixOne]

theorem ddc_curve {U : Opens (H 1)} {z : H 1} (hz : z ∈ U) :
    evaluate U z (d (direction U) (dc (direction U) (logSection U ⊗ₜ[ℂ] 1))) =
      omegaCoeff 1 scale z := by
  rw [ddc_logSection hz,curvature_one,pp_matrixOne,smul_smul,omegaCoeff_eq,
    ← Complex.ofReal_mul,coefficient,mul_one_div]

end ANNS.ChapterIII.FubiniStudy
