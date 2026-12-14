module

public import ANNS.ChapterI.EllipticBesselSup
public import ANNS.ChapterI.SupportedMultiIndex
public import ANNS.ChapterI.TestFunctionLF

/-! # Sobolev evaluation controls the actual LF topology on every fixed compact support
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


theorem bessel_jet_le (w : List (Fin n)) {d k : ℕ} (hk : d + w.length ≤ k) (f : Cut n) :
    ‖besselL2 d (wordCut w f)‖ ≤ ‖angularUnit‖^w.length * ‖besselL2 k f‖ := by
  rw [← (chartFourier n).norm_map,← (chartFourier n).norm_map (besselL2 k f),
    ← Real.norm_of_nonneg (pow_nonneg (norm_nonneg angularUnit) w.length),
    ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [besselL2_fourier d (wordCut w f),besselL2_fourier k f,
    Lp.coeFn_smul (‖angularUnit‖^w.length) (chartFourier n (besselL2 k f))] with y hv hu hs
  rw [hv,hs,Pi.smul_apply,hu,norm_smul,fourier_wordCut,norm_mul,norm_mul,norm_mul,
    Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hj : ‖flatten n y‖ ≤ 1+‖y‖^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (PiLp.norm_apply_le y i).trans (by nlinarith [sq_nonneg (‖y‖-1)])
  have hb := (derivativeWord_le w y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj _) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (by positivity))
  calc
    _ = ‖angularUnit‖^w.length * ((1+‖y‖^2)^(d+w.length) * ‖𝓕 (liftTest f) y‖) := by
      rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)

open TopologicalSpace

def stageCut (K : Compacts (Chart n)) (f : SmoothSupported.Space K) : Cut n :=
  ⟨ofContDiff _ _ f f.contDiff,K.isCompact.of_isClosed_subset
    (isClosed_tsupport _) f.tsupport_subset⟩

theorem stageCut_value {K : Compacts (Chart n)} (f : SmoothSupported.Space K) :
    (stageCut K f).val.val = (f : Chart n → ℂ) := rfl

theorem bessel_controls_stage (K : Compacts (Chart n)) (m : ℕ) :
    ∃ d : ℕ,∃ c : ℝ,0 ≤ c ∧ ∀ k ≥ d,∀ f : SmoothSupported.Space K,
      SmoothSupported.multiIndexSeminorm (Pi.basisFun ℝ (Fin n)) K m f ≤
        c * ‖besselL2 k (stageCut K f)‖ := by
  obtain ⟨d,c,hc,hh⟩ := bessel_sup n
  refine ⟨d+m,c * ‖angularUnit‖^m,by positivity,?_⟩
  intro k hk f
  change ‖SmoothSupported.multiIndexJet _ K m f‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro α
  rw [SmoothSupported.multiIndexJet_apply,mul_assoc]
  refine (hh (wordCut (canonicalWord α) (stageCut K f)) z.val).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [canonicalWord_length] using
    bessel_jet_le (canonicalWord α) (d := d) (k := k) (by rw [canonicalWord_length]; exact hk)
      (stageCut K f)

end ANNS.EllipticLocal
