module

public import ANNS.ChapterI.CircleDerivativeWeights
public import ANNS.ChapterI.CircleSmoothOperators

/-! # Actual derivatives extended to the circle Sobolev scale

The Fourier multiplier is proved to agree with the actual derivative of
every smooth periodic function. Its norm is at most one for the exact
ANNS weights. This supplies the differential map used below, rather than
postulating a derivative law for arbitrary Fourier sequences.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
open CompactDiagonal
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def derivativeFactor (k m : ℕ) (n : ℤ) : ℂ :=
  (rootWeight k n/rootWeight (k+m) n : ℝ)*((n : ℂ)*Complex.I)^m

theorem derivativeFactor_norm (k m : ℕ) (n : ℤ) :
    ‖derivativeFactor k m n‖=(rootWeight k n/rootWeight (k+m) n)*|(n : ℝ)|^m := by
  simp only [derivativeFactor,norm_mul,norm_pow,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (rootWeight_ratio_nonneg k (k+m) n)]
  congr 2
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]

theorem derivativeFactor_norm_le (k m : ℕ) (n : ℤ) : ‖derivativeFactor k m n‖ ≤ 1 := by
  rw [derivativeFactor_norm,div_mul_eq_mul_div]
  exact (div_le_one (rootWeight_pos (k+m) n)).mpr (rootWeight_derivative_le k m n)

def derivative (k m : ℕ) : Space (k+m) →L[ℂ] Space k :=
  (normalizedEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal (derivativeFactor k m) zero_le_one (derivativeFactor_norm_le k m)).comp
      (normalizedEquiv (k+m)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem derivative_normalized (k m : ℕ) (u : Space (k+m)) (n : ℤ) :
    normalizedEquiv k (derivative k m u) n=derivativeFactor k m n*normalizedEquiv (k+m) u n := rfl

theorem derivative_coefficient (k m : ℕ) (u : Space (k+m)) (n : ℤ) :
    coefficient k (derivative k m u) n=((n : ℂ)*Complex.I)^m*coefficient (k+m) u n := by
  simp only [coefficient,derivative_normalized,derivativeFactor,Complex.ofReal_div]
  field_simp [rootWeight_complex_ne k n,rootWeight_complex_ne (k+m) n]

theorem derivative_norm_le (k m : ℕ) (u : Space (k+m)) : ‖derivative k m u‖ ≤ ‖u‖ := by
  change ‖(normalizedEquiv k).symm (diagonal (derivativeFactor k m) zero_le_one
    (derivativeFactor_norm_le k m) (normalizedEquiv (k+m) u))‖ ≤ _
  rw [(normalizedEquiv k).symm.norm_map]
  simpa only [one_mul,(normalizedEquiv (k+m)).norm_map] using
    (diagonal (derivativeFactor k m) zero_le_one (derivativeFactor_norm_le k m)).le_of_opNorm_le
      (diagonal_norm_le _ _ _) (normalizedEquiv (k+m) u)

theorem smoothDerivative_fourier (m : ℕ) (f : smoothCircle) (n : ℤ) :
    fourierCoeff (smoothDerivative m f).val n=((n : ℂ)*Complex.I)^m*fourierCoeff f.val n := by
  rw [← periodicCoefficient_coe,← periodicCoefficient_coe]
  have he : (fun t : ℝ ↦ (smoothDerivative m f).val (t : AddCircle (2*Real.pi)))=
      iteratedDeriv m (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))) :=
    funext (smoothDerivative_coe m f)
  rw [he,periodicCoefficient_iteratedDeriv (smoothCircle_contDiff f) (smoothCircle_periodic f)]

theorem derivative_smooth (k m : ℕ) (f : smoothCircle) :
    derivative k m (smoothFourierLM (k+m) f)=smoothFourierLM k (smoothDerivative m f) := by
  apply coefficient_injective k
  funext n
  rw [derivative_coefficient,smoothFourierLM_coefficient,smoothFourierLM_coefficient,smoothDerivative_fourier]

theorem derivative_lower {k l : ℕ} (hkl : k ≤ l) (m : ℕ) (u : Space (l+m)) :
    lower hkl (derivative l m u)=derivative k m (lower (Nat.add_le_add_right hkl m) u) := by
  apply coefficient_injective k
  funext n
  rw [lower_coefficient,derivative_coefficient,derivative_coefficient,lower_coefficient]

end ANNS.CircleSobolev
