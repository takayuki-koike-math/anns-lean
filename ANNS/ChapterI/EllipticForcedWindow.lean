module

public import ANNS.ChapterI.EllipticForcedRegularity

/-! # Variable coefficients and forcing defined only on the given open window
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

variable {U K : Set (Chart n)}
    {H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {ψ F G : Fin r → ℕ → Chart n → ℂ}
    {σ : ℕ → ℂ}


theorem SmoothCoefficients.run_test (hA : SmoothCoefficients U A) (hU : IsOpen U)
    (hk : K ⊆ U) (hK : IsCompact K) {φ : Fin r → Chart n → ℂ}
    (hf : ∀ b,ContDiff ℝ ∞ (φ b)) (hs : ∀ b,tsupport (φ b) ⊆ K) (a : Fin r) :
    ContDiff ℝ ∞ (runSystem A φ a) := by
  have he : runSystem A φ a = fun y ↦ ∑ z,∑ b,A z y a b * diff (canonicalWord z.2) (φ b) y := rfl
  rw [he]
  apply ContDiff.sum
  intro z _
  apply ContDiff.sum
  intro b _
  have ht := (diff_support (canonicalWord z.2) (φ b)).trans (hs b)
  have h := compact_multiplier hU (diff_smooth_global _ (hf b))
    (hK.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hk) (hA z a b)
  simpa only [mul_comm] using h.1

theorem localized_pair {f g φ : Chart n → ℂ} (he : ∀ᵐ y ∂volume,y ∈ U → f y = g y)
    (hs : tsupport φ ⊆ U) : testPair f φ = testPair g φ := by
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases h : y ∈ U
  · rw [hy h]
  · rw [image_eq_zero_of_notMem_tsupport (fun hv ↦ h (hs hv)),mul_zero,mul_zero]

theorem eq_of_carrier {f g : Chart n → ℂ} (he : EqOn f g U)
    (hs : tsupport f ⊆ U) (ht : tsupport g ⊆ U) : f = g := by
  funext y
  by_cases h : y ∈ U
  · exact he h
  · exact (image_eq_zero_of_notMem_tsupport (fun hv ↦ h (hs hv))).trans
      (image_eq_zero_of_notMem_tsupport (fun hv ↦ h (ht hv))).symm

theorem smooth_L2_of_duality (hU : IsOpen U) (hx : x ∈ U)
    (hm : 0 < m) (h : EllipticAt A x) (hA : SmoothCoefficients U A)
    {u : Fin r → L2Chart n} {g : Fin r → Chart n → ℂ}
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U)
    (he : SolvesByDuality U A (fun a ↦ testPair (u a)) g) :
    SmoothNearL2 u x := by
  obtain ⟨V,hV,hxV,hv,T,he',ht⟩ := smooth_window_extension hU
    (singleton_subset_iff.mpr hx) isCompact_singleton
  have hx' := hxV (mem_singleton x)
  let B : Coefficients n r m := fun z y ↦ Matrix.of fun a b ↦ T (fun t ↦ A z t a b) y
  have hB : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ B z y a b) :=
    fun z a b ↦ ht _ (hA z a b)
  have hAB (z) (y : Chart n) (hy : y ∈ V) : A z y = B z y := by
    ext a b
    exact he' (fun t ↦ A z t a b) hy
  have hh : EllipticAt B x := by
    intro ξ hξ
    have hs : symbol B x (realCovector ξ) = symbol A x (realCovector ξ) := by
      unfold symbol symbolMatrix
      simp only [hAB _ x hx']
    rw [hs]
    exact h ξ hξ
  apply smooth_L2_global_coefficients hV hx' hm hh hB (fun a ↦ ht _ (hg a))
  intro L hl hL φ hf hs
  have hu (a) : runSystem B φ a = runSystem A φ a := by
    refine eq_of_carrier (U := V) ?_ ((run_support B hL.isClosed hs a).trans hl)
      ((run_support A hL.isClosed hs a).trans hl)
    intro y hy
    simp only [runSystem,applyOperator,hAB _ _ hy]
  simp only [hu]
  rw [he L (hl.trans hv) hL φ hf hs]
  exact Finset.sum_congr rfl fun a _ ↦ localized_pair
    (Eventually.of_forall fun _ hy ↦ he' (g a) hy) ((hs a).trans hl)

end ANNS.EllipticLocal
