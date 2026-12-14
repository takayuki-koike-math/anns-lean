module

public import ANNS.ChapterI.EllipticDistributionRegularity

/-! # Uniqueness on every overlap by testing a cutoff times the conjugate difference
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

open TopologicalSpace
variable {Ω : Opens (Chart n)} {U K : Set (Chart n)}
    {T : Fin r → LocalDistribution Ω} {g : Fin r → Chart n → ℂ}


variable {u v f : Chart n → ℂ}

theorem density_integrable (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (ht : tsupport f ⊆ U) :
    Integrable (fun y ↦ u y * f y) volume := by
  obtain ⟨h1,h2⟩ := compact_multiplier hU hf hs ht hu
  simpa only [mul_comm] using h1.continuous.integrable_of_hasCompactSupport (μ := volume) h2

theorem density_local {f u v : Chart n → ℂ} (he : EqOn u v U) (hf : tsupport f ⊆ U) :
    densityPair u f = densityPair v f := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · rw [he hy]
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf h)),mul_zero,mul_zero]

theorem density_unique (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (h : ∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      densityPair u f = densityPair v f) : EqOn u v U := by
  intro x hx
  obtain ⟨c,hc,hcs,hs,hone⟩ := cutoff_window hU (singleton_subset_iff.mpr hx) isCompact_singleton
  let t := fun y ↦ c y * (u y - v y)
  obtain ⟨ht,hts⟩ := compact_multiplier hU hc hcs hs (hu.sub hv)
  let φ := fun y ↦ c y * conj (t y)
  have hφ : ContDiff ℝ ∞ φ := hc.mul (Complex.conjCLE.contDiff.comp ht)
  have hsφ : HasCompactSupport φ := hcs.mul_right
  have hvφ : tsupport φ ⊆ U := tsupport_mul_subset_left.trans hs
  have hh := h φ hφ hsφ hvφ
  have he : ((∫ y,‖t y‖^2 : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal,← sub_eq_zero.mpr hh]
    unfold densityPair
    rw [← integral_sub (density_integrable hU hu hφ hsφ hvφ)
      (density_integrable hU hv hφ hsφ hvφ)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← sub_mul]
    unfold φ t
    ring
  by_contra hn
  have hne : t x ≠ 0 := by
    unfold t
    rw [show c x = 1 from interior_subset (hone (mem_singleton _)),one_mul]
    exact sub_ne_zero.mpr hn
  have hcont : Continuous (fun y ↦ ‖t y‖^2) := by
    have hh' : Continuous t := ht.continuous
    fun_prop
  have hcs' : HasCompactSupport (fun y ↦ ‖t y‖^2) :=
    hts.comp_left (g := fun z : ℂ ↦ ‖z‖^2) (by simp)
  have hp := hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) (x := x) hcs' (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  exact hp.ne' (Complex.ofReal_eq_zero.mp he)

theorem IsRepresentative.unique (hU : IsOpen U)
    {b : Fin r → Chart n → ℂ} (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U)
    (hb : ∀ a,ContDiffOn ℝ ∞ (b a) U) (h : IsRepresentative T g U) (h' : IsRepresentative T b U)
    (a : Fin r) : EqOn (g a) (b a) U :=
  density_unique hU (hg a) (hb a) fun f hf hs ht ↦ (h a f hf hs ht).symm.trans (h' a f hf hs ht)

theorem IsRepresentative.mono {V : Set (Chart n)} (h : IsRepresentative T g U) (hs : V ⊆ U) :
    IsRepresentative T g V :=
  fun a f hf hc ht ↦ h a f hf hc (ht.trans hs)

end ANNS.EllipticLocal
