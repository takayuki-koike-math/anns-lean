module

public import ANNS.ChapterI.GardingHomogeneous
public import ANNS.ChapterI.EllipticFourierTranslations

/-! # From an almost-everywhere Fourier inequality to a bound by a real L² pairing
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
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}


abbrev FrequencyLp (n : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean n))

theorem real_pair_bound (D : ℝ) (u : FrequencyLp n) (v w : Fin r → FrequencyLp n)
    (h : ∀ᵐ y ∂volume,‖u y‖^2 ≤ D * (∑ a,conj (v a y) * w a y).re) :
    ‖u‖^2 ≤ D * (∑ a,inner ℂ (v a) (w a)).re := by
  have hi (a : Fin r) : Integrable (fun y ↦ inner ℂ (v a y) (w a y)) volume :=
    L2.integrable_inner _ _
  have hs := integrable_finsetSum Finset.univ fun a _ ↦ hi a
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun a _ ↦ hi a),← RCLike.re_eq_complex_re,← integral_re hs,
    ← integral_const_mul,@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_mono_ae (L2.integrable_inner _ _).re (hs.re.const_mul D)
  filter_upwards [h] with y hy
  rw [← norm_sq_eq_re_inner]
  simpa only [RCLike.inner_apply,mul_comm,RCLike.re_eq_complex_re] using hy

end ANNS.EllipticLocal
