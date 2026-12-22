module

public import ANNS.ChapterIII.LeviQuadratic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions

/-! # ANNS III.2.158. Separating the pluriharmonic and positive parts of a real Hessian -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}

open Complex
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

def part (L : H n →L[ℝ] F) : H n →L[ℂ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => L v - I • L (I • v)
    map_add' := by intro x y; simp only [map_add,smul_add]; abel
    map_smul' := by
      intro a v
      change L (a • v) - I • L (I • (a • v)) = a • (L v - I • L (I • v))
      have e (w : H n) : a • w = a.re • w + a.im • I • w := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul,← add_smul,re_add_im]
      have h (w : F) : a • w = a.re • w + a.im • I • w := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul,← add_smul,re_add_im]
      rw [e,h,smul_add,smul_comm I a.re,smul_comm I a.im,
        smul_smul,I_mul_I,neg_one_smul]
      simp only [map_add,map_smul,map_neg,smul_add,smul_sub,smul_neg,
        smul_comm I a.re,smul_comm I a.im,smul_smul,I_mul_I,neg_one_smul]
      abel }


def linearPart (L : H n →L[ℝ] ℝ) : H n →L[ℂ] ℂ := part (ofRealCLM.comp L)

theorem linearPart_re (L : H n →L[ℝ] ℝ) (z : H n) : (linearPart L z).re = L z := by
  change ((L z : ℂ) - I * (L (I • z) : ℂ)).re = _
  simp

abbrev Hess (n : ℕ) := H n →L[ℝ] H n →L[ℝ] ℝ

def firstPart (B : Hess n) : H n →L[ℝ] H n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => linearPart (B z)
    map_add' := by
      intro x y
      ext v
      change (↑(B (x+y) v) - I * ↑(B (x+y) (I • v))) =
        (↑(B x v) - I * ↑(B x (I • v))) + (↑(B y v) - I * ↑(B y (I • v)))
      simp; ring
    map_smul' := by
      intro a x
      ext v
      change (↑(B (a • x) v) - I * ↑(B (a • x) (I • v))) =
        a • ((B x v : ℂ) - I * ↑(B x (I • v)))
      simp [real_smul]; ring }

def holQuad (B : Hess n) (z : H n) : ℂ := part (firstPart B) z z / 4

theorem holQuad_re (B : Hess n) (z : H n) :
    (holQuad B z).re = (B z z - B (I • z) (I • z)) / 4 := by
  change (((↑(B z z) - I * ↑(B z (I • z))) -
    I * (↑(B (I • z) z) - I * ↑(B (I • z) (I • z)))) / 4 : ℂ).re = _
  rw [← show ((4:ℝ) : ℂ) = 4 by norm_num,Complex.div_ofReal_re]
  simp

theorem holQuad_analytic (B : Hess n) (z : H n) : AnalyticAt ℂ (holQuad B) z :=
  (((part (firstPart B)).analyticAt_bilinear (z,z)).comp
    (f := fun x : H n => (x,x)) (analyticAt_id.prod analyticAt_id)).div
      analyticAt_const (by norm_num)
def bilSq (B : Hess n) (z : H n) : ℝ := B z z

theorem bilSq_smooth (B : Hess n) : ContDiff ℝ 2 (bilSq B) :=
  B.contDiff.clm_apply contDiff_id

theorem bilSq_fderiv (B : Hess n) : fderiv ℝ (bilSq B) = ⇑(B + B.flip) := by
  funext z
  have e := (B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)).fderiv
  unfold bilSq
  rw [show (fun w => B w w) = (fun w => B (id w) (id w)) from rfl,e]
  ext v
  rfl

def twist (B : Hess n) : Hess n :=
  let L := (I • ContinuousLinearMap.id ℂ (H n)).restrictScalars ℝ
  ((B.comp L).flip.comp L).flip

def correction (B : Hess n) := (4:ℝ)⁻¹ • (B - twist B)

theorem correction_eq (B : Hess n) (z : H n) :
    bilSq (correction B) z = (holQuad B z).re := by
  rw [holQuad_re]
  rw [div_eq_inv_mul]
  rfl

theorem bilSq_hess (B : Hess n) (z v : H n) :
    fderiv ℝ (fderiv ℝ (bilSq B)) z v v = 2 * B v v := by
  rw [bilSq_fderiv,(B + B.flip).fderiv]
  simp [two_mul]

/-- Subtract the real part of one holomorphic quadratic polynomial,
    fixed at the central point. The real Hessian left over at the point
    is twice the Levi form. -/
def corrected (f : H n → ℝ) (x : H n) :=
  f - bilSq (correction (hessian f x))

theorem hessian_corrected (a : ContDiffAt ℝ 2 f x) (v : H n) :
    hessian (corrected f x) x v v = 2 * Chain.quad f x v := by
  change sndD (fun y => f y - bilSq (correction (hessian f x)) y) x v v = _
  rw [sndD_sub a (bilSq_smooth _).contDiffAt,Chain.quad_real]
  unfold sndD
  rw [bilSq_hess]
  change hessian f x v v - 2 * ((4:ℝ)⁻¹ *
    (hessian f x v v - hessian f x (I • v) (I • v))) =
    2 * ((hessian f x v v + hessian f x (I • v) (I • v)) / 4)
  ring

theorem positive_corrected (a : ContDiffAt ℝ 2 f x) (b : StrictAt (Plane.ofReal f) x) :
    Positive (hessian (corrected f x) x) := by
  intro v t
  rw [hessian_corrected a]
  exact mul_pos (by norm_num) ((Chain.strict_at a).mp b v t)

end ANNS.ChapterIII.Bumping.Support
