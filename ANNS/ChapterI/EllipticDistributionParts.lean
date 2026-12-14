module

public import ANNS.ChapterI.EllipticDistributionUniqueness

/-! # Integration by parts for the complex bilinear transpose on an arbitrary open set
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


variable {v f a : Chart n → ℂ}

theorem density_word_global (hv : ContDiff ℝ ∞ v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : List (Fin n)) :
    densityPair (diff w v) f = (-1:ℂ)^w.length * densityPair v (diff w.reverse f) := by
  induction w generalizing f with
  | nil => simp [diff_nil]
  | cons i w ih =>
    have hd := diff_smooth_global [i] hf
    have ht : HasCompactSupport (diff [i] f) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (diff_support [i] f)
    have he : densityPair (diff (i::w) v) f = - densityPair (diff w v) (diff [i] f) := by
      have h := CompactBilinearAdjoint.directional_adjoint volume (ContinuousLinearMap.mul ℝ ℂ)
        (diff_smooth_global w hv) hf hc (Pi.basisFun ℝ (Fin n) i)
      simp only [map_neg,integral_neg] at h
      exact h
    rw [he,ih hd ht,List.length_cons,List.reverse_cons,diff_append,pow_succ]
    ring

theorem density_word (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (w : List (Fin n)) :
    densityPair (diff w v) f = (-1:ℂ)^w.length * densityPair v (diff w.reverse f) := by
  obtain ⟨V,hV,hv',_,L,he,hl⟩ := smooth_window_extension hU hs hc
  rw [density_local (diff_congr hV (he v) w) hv',
    density_local (he v) ((diff_support _ _).trans hv'),density_word_global (hl v hv) hf hc w]

theorem transpose_term_test (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (w : List (Fin n)) :
    ContDiff ℝ ∞ (transposeTerm w a f) ∧ tsupport (transposeTerm w a f) ⊆ tsupport f := by
  have hv : ContDiff ℝ ∞ (fun y ↦ a y * f y) := by
    simpa only [mul_comm] using (compact_multiplier hU hf hc hs ha).1
  exact ⟨contDiff_const.mul (diff_smooth_global w.reverse hv),
    tsupport_mul_subset_right.trans ((diff_support _ _).trans tsupport_mul_subset_right)⟩

theorem density_transpose (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hv : ContDiffOn ℝ ∞ v U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (w : List (Fin n)) :
    densityPair v (transposeTerm w a f) = densityPair (fun y ↦ a y * diff w v y) f := by
  have hv' : ContDiff ℝ ∞ (fun y ↦ a y * f y) := by
    simpa only [mul_comm] using (compact_multiplier hU hf hc hs ha).1
  have he := density_word hU hv hv' hc.mul_left (tsupport_mul_subset_right.trans hs) w
  refine Eq.trans ?_ (he.symm.trans ?_)
  · unfold densityPair
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_left_comm _ _ _
  · apply integral_congr_ae
    filter_upwards with y
    ring

end ANNS.EllipticLocal
