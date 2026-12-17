module

public import ANNS.ChapterIII.LeviPair
public import ANNS.ChapterIII.JetCorrection

/-! # ANNS III.1.11. The complex Hessian matrix and its Hermitian pairing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Levi

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {f g : H n → ℂ} {x : H n}

def hessian (f : H n → ℂ) (x : H n) : Mat n := Matrix.of fun i j ↦ levi f x (e i) (e j)

theorem hessian_apply (f : H n → ℂ) (x : H n) (i j : Fin n) :
    hessian f x i j = D (fun z ↦ Db f z (e j)) x (e i) := rfl

theorem levi_matrix (hf : ContDiffAt ℝ 2 f x) (u v : H n) :
    levi f x u v = h (hessian f x) u v := by
  rw [h_matrix]
  change leviMap f x hf u v = _
  conv_lhs => rw [← NormalCoordinates.coordinates_sum u,← NormalCoordinates.coordinates_sum v]
  simp only [map_sum,LinearMap.sum_apply,map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct, Finset.mul_sum, Pi.star_apply,star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change conj (v j) * (u i * hessian f x i j) = _
    ring

theorem hessian_real (hf : ContDiffAt ℝ 2 f x) (hr : ∀ᶠ z in 𝓝 x, conj (f z) = f z) :
    (hessian f x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact (levi_real hf hr (e i) (e j)).symm

theorem levi_continuous (hf : ContDiffAt ℝ 2 f x) (u v : H n) :
    ContinuousAt (fun z ↦ levi f z u v) x := by
  have hd := ((smooth_Db hf v).fderiv_right (m := 0) (by norm_num)).continuousAt
  have ht (w : H n) := hd.clm_apply (continuousAt_const (y := w))
  exact ((ht u).sub (continuousAt_const.mul (ht (I • u)))).div_const _

theorem hessian_continuous (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (hessian f) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ levi_continuous hf (e i) (e j)

theorem hessian_zero_of_Db (hf : ∀ᶠ z in 𝓝 x, ∀ i, Db f z (e i) = 0) :
    hessian f x = 0 := by
  ext i j
  exact levi_zero_Db (hf.mono fun _ h ↦ h j) (e i)

theorem hessian_zero_of_D (hf : ContDiffAt ℝ 2 f x)
    (hz : ∀ᶠ z in 𝓝 x, ∀ i, D f z (e i) = 0) : hessian f x = 0 := by
  ext i j
  exact levi_zero_D hf (hz.mono fun _ h ↦ h i) (e j)

end ANNS.ChapterIII.Levi
