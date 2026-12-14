module

public import ANNS.ChapterI.EllipticBesselOperator

/-! # Uniform evaluation estimates for compactly supported smooth functions

The inverse Fourier kernel has an L² majorant at a finite, dimension-dependent order.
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


def besselL2 (k : ℕ) (f : Cut n) : L2Chart n := jet (zeroIndex n) (besselCut k f)

theorem besselL2_fourier (k : ℕ) (f : Cut n) :
    chartFourier n (besselL2 k f) =ᵐ[volume]
      fun y ↦ (((1+‖y‖^2)^k : ℝ) : ℂ) * 𝓕 (liftTest f) y :=
  (fourier_value _).trans (Eventually.of_forall (fourier_bessel k f))

theorem bessel_decay (n : ℕ) :
    ∃ d : ℕ,MemLp (fun y : Euclidean n ↦ (((1+‖y‖^2)^d : ℝ) : ℂ)⁻¹) 2 volume := by
  let d := Module.finrank ℝ (Euclidean n) + 1
  refine ⟨d,(memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_⟩
  have hd : (Module.finrank ℝ (Euclidean n) : ℝ) < 4 * (d : ℝ) := by
    unfold d
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (Euclidean n))]
  apply (integrable_rpow_neg_one_add_norm_sq hd).congr
  filter_upwards with y
  rw [norm_inv,Complex.norm_of_nonneg (by positivity),
    show -(4 * (d:ℝ))/2 = -((d * 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity),Real.rpow_natCast,pow_mul,inv_pow]

theorem frequency_abs_pair (v u : L2Frequency n) :
    (∫ y, ‖v y‖ * ‖u y‖) ≤ ‖v‖ * ‖u‖ := by
  have he : inner ℂ (absVector v) (absVector u) = ((∫ y, ‖v y‖ * ‖u y‖ : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [absVector_ae v,absVector_ae u] with y hy hz
    rw [hy,hz,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (absVector v) (absVector u)
  rw [he,absVector_norm,absVector_norm,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem bessel_sup (n : ℕ) :
    ∃ d : ℕ, ∃ c : ℝ,0 ≤ c ∧ ∀ (f : Cut n) (x : Chart n),
      ‖f.val.val x‖ ≤ c * ‖besselL2 d f‖ := by
  obtain ⟨d,hd⟩ := bessel_decay n
  let v := hd.toLp _
  refine ⟨d,‖v‖,norm_nonneg _,?_⟩
  intro f x
  let u := chartFourier n (besselL2 d f)
  obtain ⟨z,rfl⟩ := (flatten n).surjective x
  change ‖liftTest f z‖ ≤ _
  have h := frequency_abs_pair v u
  unfold u at h
  rw [LinearIsometry.norm_map] at h
  apply le_trans _ h
  have hf : 𝓕⁻ (𝓕 (liftTest f) : 𝓢(Euclidean n,ℂ)) = liftTest f :=
    FourierTransform.fourierInv_fourier_eq _
  rw [← hf,SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq]
  have hi : Integrable (fun y ↦ ‖v y‖ * ‖u y‖) volume :=
    (Lp.memLp v).norm.integrable_mul (Lp.memLp u).norm
  apply norm_integral_le_of_norm_le hi
  filter_upwards [hd.coeFn_toLp,besselL2_fourier d f] with y hv hu
  have hd' : (((1+‖y‖^2)^d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold v u
  rw [hv,hu,← norm_mul,inv_mul_cancel_left₀ hd']
  simp

end ANNS.EllipticLocal
