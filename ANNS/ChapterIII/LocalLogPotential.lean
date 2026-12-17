module

public import ANNS.ChapterIII.LogarithmicHessian

/-! # ANNS III.2.23. Computing a Hessian from a positive real potential on a neighborhood -/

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

theorem hessian_congr {f g : H n → ℂ} (h : f =ᶠ[𝓝 x] g) :
    hessian f x = hessian g x :=
  Matrix.ext fun _ _ ↦ levi_congr h _ _

theorem hessian_affine_of_smooth {f : H n → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (a b : ℝ) (hx : x ∈ U) :
    hessian (fun z ↦ ((a*f z + b : ℝ) : ℂ)) x =
      (a : ℂ) • hessian (fun z ↦ (f z : ℂ)) x := by
  have hr := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hs := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const (c := a) |>.mul hf).add (contDiffOn_const (c := b)))
  let r := ofSmooth _ hr
  let s := ofSmooth _ hs
  have he (z : H n) (hz : z ∈ U) : s.val z = (a : ℂ) * r.val z + b := by
    rw [show s.val z = ((a*f z + b : ℝ) : ℂ) from (ofSmooth_eq _ hs hz).eq_of_nhds,
      show r.val z = (f z : ℂ) from (ofSmooth_eq _ hr hz).eq_of_nhds,
      Complex.ofReal_add,Complex.ofReal_mul]
  exact (hessian_congr (ofSmooth_eq _ hs hx)).symm.trans
    ((hessian_affine _ _ he hx).trans (congrArg ((a : ℂ) • ·) (hessian_congr (ofSmooth_eq _ hr hx))))

theorem hessian_log_real {f : H n → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ z ∈ U, 0 < f z) (hx : x ∈ U) (i j : Fin n) :
    let r (z : H n) := (f z : ℂ)
    hessian (fun z ↦ (Real.log (f z) : ℂ)) x i j =
      (r x * hessian r x i j - D r x (e i) * Db r x (e j)) / r x ^ 2 := by
  have hr := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hs := Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.log (fun z hz ↦ (hp z hz).ne'))
  let r := ofSmooth _ hr
  let s := ofSmooth _ hs
  have he (z : H n) (hz : z ∈ U) : r.val z = exp (s.val z) := by
    rw [show s.val z = (Real.log (f z) : ℂ) from (ofSmooth_eq _ hs hz).eq_of_nhds,
      show r.val z = (f z : ℂ) from (ofSmooth_eq _ hr hz).eq_of_nhds,
      ← Complex.ofReal_exp,Real.exp_log (hp z hz)]
  have eq := log_hessian he hx i j
  rw [hessian_congr (ofSmooth_eq _ hs hx),hessian_congr (ofSmooth_eq _ hr hx),
    D_congr (ofSmooth_eq _ hr hx),Db_congr (ofSmooth_eq _ hr hx),
    (ofSmooth_eq _ hr hx).eq_of_nhds] at eq
  exact eq

end ANNS.ChapterIII.FubiniStudy
