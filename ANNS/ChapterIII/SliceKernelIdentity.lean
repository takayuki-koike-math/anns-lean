module

public import ANNS.ChapterIII.SliceLinearity

/-! # ANNS III.2.114. The plane identity of Exercise II.1 on each coordinate line -/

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

theorem line_dir (i : Fin n) (hf : ContDiff ℝ ∞ f) (z : H n) (w v : ℂ) :
    fderiv ℝ (line i f z) w v =
      fderiv ℝ f (z + w • e i) (v • e i) := by
  have he := ((hasFDerivAt_id (𝕜 := ℝ) w).smul_const (e i)).const_add z
  have hf' := (hf.differentiable (by simp) (z+w • e i)).hasFDerivAt.comp
    (f := fun y : ℂ ↦ z + y • e i) w he
  exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hf'.fderiv

theorem line_dbar (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (z : H n) :
    ∃ ψ : ANNS.OneVariable.Test (⊤ : Opens ℂ), ψ 0 = f z ∧
      ∀ w,ANNS.OneVariable.dbar ψ w = Db f (z+w • e i) (e i) := by
  let ψ : ANNS.OneVariable.Test (⊤ : Opens ℂ) :=
    ⟨_,line_smooth i hf z,line_compact i hk z,subset_univ _⟩
  refine ⟨ψ,show line i f z 0 = f z by simp [line],?_⟩
  intro w
  change (2:ℂ)⁻¹ * (fderiv ℝ (line i f z) w 1 +
    Complex.I * fderiv ℝ (line i f z) w Complex.I) = _
  rw [line_dir i hf,line_dir i hf,one_smul,Db]
  ring

theorem solveOne_partial (i : Fin n) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (z : H n) :
    solveOne i (fun y ↦ Db f y (e i)) z = f z := by
  obtain ⟨ψ,hz,hd⟩ := line_dbar i hf hk z
  have he := kernel_dbar 0 ψ
  simp only [sub_zero,hz,hd] at he
  rw [solveOne_integral,he,neg_mul,neg_neg,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

end ANNS.ChapterIII.LocalDolbeault
