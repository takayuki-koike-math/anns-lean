module

public import ANNS.ChapterI.LaplacianSobolev

/-! # Actual vector-valued Schwartz L2 integration by parts

The complex inner product is treated as a continuous real bilinear map,
so mathlib's vector-valued integration-by-parts theorem applies directly.
These identities are for actual Haar L2 classes, including conjugation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology LineDeriv
open scoped SchwartzMap Laplacian

namespace ANNS.SchwartzEnergy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def innerBilinear : F →L[ℝ] F →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun x y : F ↦ inner ℂ x y)
    (fun x y z ↦ inner_add_left x y z)
    (fun c x y ↦ by rw [← Complex.coe_smul]; exact inner_smul_real_left x y c)
    (fun x y z ↦ inner_add_right x y z)
    (fun c x y ↦ by rw [← Complex.coe_smul]; exact inner_smul_real_right x y c)).mkContinuous₂
    1 (fun x y ↦ by simpa using norm_inner_le_norm x y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem derivative_skew (f g : 𝓢(E,F)) (v : E) :
    inner ℂ (f.toLp 2 μ) ((lineDerivOp v g).toLp 2 μ)=
      -inner ℂ ((lineDerivOp v f).toLp 2 μ) (g.toLp 2 μ) := by
  simp only [SchwartzMap.inner_toL2_toL2_eq]
  exact SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left f g innerBilinear v

theorem derivative_skew_left (f g : 𝓢(E,F)) (v : E) :
    inner ℂ ((lineDerivOp v f).toLp 2 μ) (g.toLp 2 μ)=
      -inner ℂ (f.toLp 2 μ) ((lineDerivOp v g).toLp 2 μ) := by
  rw [derivative_skew]
  simp

end ANNS.SchwartzEnergy
