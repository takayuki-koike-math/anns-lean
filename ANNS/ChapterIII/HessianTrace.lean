module

public import ANNS.ChapterIII.Hessian
public import ANNS.ChapterIII.DbarCoordinate
public import ANNS.ChapterI.WirtingerSobolev
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # ANNS III.1.11. Trace of the complex Hessian and the sign in (36) -/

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

open CauchyRiemann WeakWirtinger WirtingerSobolev InnerProductSpace
open scoped Laplacian

/-- The convention of (36) is the negative of mathlib's Euclidean Laplacian.
We transport to the Hilbert norm before taking the trace. -/
def annsLaplacian (f : H n → ℂ) (x : H n) : ℂ :=
  -Δ (f ∘ coords n) ((coords n).symm x)

theorem mathlib_laplacian {g : Space n → ℂ} {z : Space n} (hg : ContDiffAt ℝ 2 g z) :
    Δ g z = ∑ i, 4 * levi g z (realDirection i) (realDirection i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (realBasis n)]
  dsimp only
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,realBasis_zero,realBasis_one,levi_diag hg]
  have he : I • realDirection i = imagDirection i := smul_realDirection _ _
  rw [he,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  simp only [second,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem formula_36 (hf : ContDiffAt ℝ 2 f x) :
    annsLaplacian f x = -4 * (hessian f x).trace := by
  let y := (coords n).symm x
  have he : coords n y = x := (coords n).apply_symm_apply _
  have hf' : ContDiffAt ℝ 2 f (coords n y) := he.symm ▸ hf
  let L : Space n →L[ℝ] H n := (coords n).toContinuousLinearMap.restrictScalars ℝ
  have hg : ContDiffAt ℝ 2 (f ∘ coords n) y :=
    hf'.comp (f := L) y L.contDiff.contDiffAt
  have h (i : Fin n) :
      levi (f ∘ coords n) y (realDirection i) (realDirection i) = hessian f x i i := by
    refine (levi_linear (coords n).toContinuousLinearMap hf' (realDirection i) (realDirection i)).trans ?_
    change levi f (coords n y) (e i) (e i) = _
    rw [he]
    rfl
  change -(Δ (f ∘ coords n) y) = _
  rw [mathlib_laplacian hg,Matrix.trace,neg_mul,Finset.mul_sum]
  simp only [h,Matrix.diag_apply]

theorem remark_1_11 (hf : ContDiffAt ℝ 2 f x) :
    (hessian f x).trace = -(1/4 : ℂ) * annsLaplacian f x := by
  rw [formula_36 hf]
  ring

theorem harmonic_of_zero (hf : ContDiffAt ℝ 2 f x) (hz : hessian f x = 0) :
    annsLaplacian f x = 0 := by rw [formula_36 hf,hz,Matrix.trace_zero,mul_zero]

theorem harmonic_of_partial (hf : ContDiffAt ℝ 2 f x)
    (h : (∀ᶠ z in 𝓝 x, ∀ i, D f z (e i) = 0) ∨
      (∀ᶠ z in 𝓝 x, ∀ i, Db f z (e i) = 0)) : annsLaplacian f x = 0 :=
  harmonic_of_zero hf (h.elim (hessian_zero_of_D hf) hessian_zero_of_Db)

end ANNS.ChapterIII.Levi
