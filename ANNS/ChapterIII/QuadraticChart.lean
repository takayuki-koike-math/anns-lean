module

public import ANNS.ChapterIII.JetCorrection

/-! # ANNS III.1.9. The actual quadratic coordinate polynomial and its first two derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def polynomial (x : H n) (L : Map n) (B : Bilin n) (w : H n) : H n :=
  x + L w + (1/2:ℂ) • B w w

@[simp] theorem polynomial_zero (x : H n) (L : Map n) (B : Bilin n) :
    polynomial x L B 0 = x := by simp [polynomial]

theorem polynomial_analytic (x : H n) (L : Map n) (B : Bilin n) (w : H n) :
    AnalyticAt ℂ (polynomial x L B) w := by
  have hb : AnalyticAt ℂ (fun z ↦ B z z) w :=
    (B.analyticAt_bilinear (w,w)).comp (f := fun z ↦ (z,z)) (analyticAt_id.prod analyticAt_id)
  exact (analyticAt_const.add (L.analyticAt w)).add ((show AnalyticAt ℂ (fun _ : H n ↦ (1/2:ℂ)) w from analyticAt_const).smul hb)

theorem polynomial_deriv (x : H n) (L : Map n) {B : Bilin n}
    (hb : ∀ u v, B u v = B v u) (w : H n) :
    fderiv ℂ (polynomial x L B) w = L + B w := by
  have hd := (L.hasFDerivAt (x := w)).const_add x |>.add
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℂ) w)).const_smul (1/2:ℂ))
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change L v + (1/2:ℂ) • (B w v + B v w) = L v + B w v
  rw [hb v w,← two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

theorem polynomial_jacobian (x : H n) (L : Map n) {B : Bilin n}
    (hb : ∀ u v, B u v = B v u) : fderiv ℂ (polynomial x L B) 0 = L := by
  rw [polynomial_deriv x L hb,map_zero,add_zero]

theorem polynomial_second (x : H n) (L : Map n) {B : Bilin n}
    (hb : ∀ u v, B u v = B v u) : fderiv ℂ (fderiv ℂ (polynomial x L B)) 0 = B := by
  have he : fderiv ℂ (polynomial x L B) = fun w ↦ L + B w := funext (polynomial_deriv x L hb)
  rw [he,fderiv_const_add,B.fderiv]

/-- The first derivative is invertible at 0 even for a nonsymmetric presentation of the
quadratic coefficients. -/
theorem jacobian_zero (x : H n) (L : Map n) (B : Bilin n) :
    fderiv ℂ (polynomial x L B) 0 = L := by
  have hd := (L.hasFDerivAt (x := 0)).const_add x |>.add
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℂ) 0)).const_smul (1/2:ℂ))
  refine hd.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change L v + (1/2:ℂ) • (B 0 v + B v 0) = L v
  simp

theorem polynomial_coordinates (x : H n) (L : Map n) (B : Bilin n) (w : H n) (i : Fin n) :
    polynomial x L B w i = x i + (LinearMap.toMatrix' L.toLinearMap *ᵥ w) i +
      ∑ p, ∑ q, ((1/2:ℂ) * B (e p) (e q) i) * w p * w q := by
  rw [polynomial,LinearMap.toMatrix'_mulVec,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  conv_lhs => rw [← coordinates_sum w,map_sum]
  simp only [sum_apply,smul_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end ANNS.ChapterIII.NormalCoordinates
