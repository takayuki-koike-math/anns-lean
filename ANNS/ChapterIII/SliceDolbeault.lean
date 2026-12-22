module

public import ANNS.ChapterIII.SliceDerivative
public import ANNS.ChapterIII.SliceKernelIdentity

/-! # ANNS III.2.114. A simultaneous right inverse commuting with all constant barred derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

theorem solveOne_Db (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (z v : H n) : Db (solveOne i f) z v = solveOne i (fun y ↦ Db f y v) z := by
  let d := fun w : H n ↦ fun y ↦ fderiv ℝ f y w
  have hd (w : H n) : ContDiff ℝ ∞ (d w) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hc (w : H n) : HasCompactSupport (d w) := hk.fderiv_apply ℝ w
  have he : (fun y ↦ Db f y v) =
      (2:ℂ)⁻¹ • (d v + Complex.I • d (Complex.I • v)) := by
    funext x
    simp only [Db,d,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hs : ContDiff ℝ ∞ (Complex.I • d (Complex.I • v)) :=
    (contDiff_const (c := Complex.I)).smul (hd _)
  have ht : HasCompactSupport (Complex.I • d (Complex.I • v)) :=
    HasCompactSupport.smul_left (f := fun _ ↦ Complex.I) (hc (Complex.I • v))
  rw [he,solveOne_smul,solveOne_add i (hd v) (hc v) hs ht,solveOne_smul,Db,solveOne_deriv i hf hk,solveOne_deriv i hf hk]
  unfold d
  ring

theorem Db_solveOne (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (z : H n) : Db (solveOne i f) z (e i) = f z := by
  rw [solveOne_Db i hf hk,solveOne_partial i hf hk]

theorem partial_test (i : Fin n) (ψ : Test Ω) (z : H n) :
    partialOp (TestOp Ω) .anti i ψ z = Db ψ z (e i) := by
  change (1/2:ℂ) * (fderiv ℝ ψ z (e i) + Complex.I * fderiv ℝ ψ z (Complex.I • e i)) = _
  rw [Db]
  ring

end ANNS.ChapterIII.LocalDolbeault
