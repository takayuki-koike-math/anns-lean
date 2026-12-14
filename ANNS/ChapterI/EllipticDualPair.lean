module

public import ANNS.ChapterI.EllipticNormingTests

/-! # Scalar tests and L² domination without global hypotheses on the representatives
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

def testPair (F G : Chart n → ℂ) : ℂ := ∫ y,conj (F y) * G y

theorem testPair_eq_inner {v u : L2Chart n} {F G : Chart n → ℂ}
    (hv : v =ᵐ[volume] F) (hu : u =ᵐ[volume] G) :
    testPair F G = inner ℂ v u := by
  rw [testPair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv,hu] with y hy hz
  rw [hy,hz,RCLike.inner_apply,mul_comm]

theorem abs_pair (v u : L2Chart n) :
    (∫ y, ‖v y‖ * ‖u y‖) ≤ ‖v‖ * ‖u‖ := by
  have he : inner ℂ (absVector v) (absVector u) = ((∫ y, ‖v y‖ * ‖u y‖ : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [absVector_ae v,absVector_ae u] with y hy hz
    rw [hy,hz,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (absVector v) (absVector u)
  rw [he,absVector_norm,absVector_norm,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem integral_product_bound (v u : L2Chart n) {F : Chart n → ℂ}
    (h : ∀ᵐ y ∂volume, ‖F y‖ ≤ ‖v y‖ * ‖u y‖) :
    ‖∫ y,F y‖ ≤ ‖v‖ * ‖u‖ := by
  apply le_trans _ (abs_pair v u)
  have hi : Integrable (fun y ↦ ‖v y‖ * ‖u y‖) volume :=
    (Lp.memLp v).norm.integrable_mul (Lp.memLp u).norm
  exact norm_integral_le_of_norm_le hi h

theorem testPair_bound (v u : L2Chart n) {F G : Chart n → ℂ}
    (h : ∀ᵐ y ∂volume, ‖F y‖ * ‖G y‖ ≤ ‖v y‖ * ‖u y‖) :
    ‖testPair F G‖ ≤ ‖v‖ * ‖u‖ := by
  apply integral_product_bound
  filter_upwards [h] with y hy
  rwa [norm_mul,Complex.norm_conj]

end ANNS.EllipticLocal
