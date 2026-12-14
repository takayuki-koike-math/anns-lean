module

public import ANNS.ChapterI.EllipticDualPair

/-! # Multiplication and perturbation of coefficients in weak scalar tests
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

variable {F G H c : Chart n → ℂ}

theorem test_integrable (hf : Continuous F) (hg : Continuous G)
    (hc : HasCompactSupport F ∨ HasCompactSupport G) :
    Integrable (fun y ↦ conj (F y) * G y) volume := by
  apply (hf.star.mul hg).integrable_of_hasCompactSupport
  rcases hc with h|h
  · exact (h.comp_left (g := star) (by simp)).mul_right
  · exact h.mul_left

theorem testPair_sub (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hc : HasCompactSupport F ∨ (HasCompactSupport G ∧ HasCompactSupport H)) :
    testPair F G - testPair F H = testPair F (fun y ↦ G y - H y) := by
  unfold testPair
  simp only [mul_sub]
  exact (integral_sub (test_integrable hf hg (hc.imp_right And.left))
    (test_integrable hf hh (hc.imp_right And.right))).symm

theorem testPair_sub_left (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hc : HasCompactSupport H) :
    testPair F H - testPair G H = testPair (fun y ↦ F y - G y) H := by
  unfold testPair
  simp only [map_sub,sub_mul]
  exact (integral_sub (test_integrable hf hh (Or.inr hc))
    (test_integrable hg hh (Or.inr hc))).symm

theorem testPair_mul (F c G : Chart n → ℂ) :
    testPair F (fun y ↦ c y * G y) = testPair (fun y ↦ conj (c y) * F y) G := by
  unfold testPair
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,starRingEnd_self_apply]
  ring

theorem scalar_perturb {K : Set (Chart n)} {δ : ℝ} (hδ : 0 ≤ δ)
    {v u : L2Chart n} (hv : v =ᵐ[volume] F) (hu : u =ᵐ[volume] G)
    (hf : Continuous F) (hg : Continuous G) (hc : Continuous c)
    (hF : HasCompactSupport F) (hs : tsupport F ⊆ K) (d : ℂ) (h : ∀ y ∈ K, ‖d - c y‖ ≤ δ) :
    ‖testPair F (fun y ↦ d * G y) - testPair F (fun y ↦ c y * G y)‖ ≤
      ‖v‖ * (δ * ‖u‖) := by
  rw [testPair_sub (G := fun y ↦ d * G y) (H := fun y ↦ c y * G y) hf (continuous_const.mul hg) (hc.mul hg) (Or.inl hF),
    ← Real.norm_of_nonneg hδ,← norm_smul]
  apply testPair_bound
  filter_upwards [hv,hu,Lp.coeFn_smul δ u] with y hy hz hd
  rw [hy,hd,Pi.smul_apply,hz,norm_smul,Real.norm_of_nonneg hδ,← sub_mul,norm_mul]
  by_cases hk : y ∈ K
  · gcongr
    exact h y hk
  · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hk (hs h))]

end ANNS.EllipticLocal
