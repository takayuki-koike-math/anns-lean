module

public import ANNS.ChapterI.EllipticDualLimits
public import ANNS.ChapterI.EllipticDifferenceSupports

/-! # Translation and summation by parts on scalar tests

The second identity moves a single difference to the test. The unused translated factor remains controlled on every interior compact set.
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

variable {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {k l : ℕ}


def backwards (i : Fin n) (G : ℕ → Chart n → ℂ) (t : ℕ) (x : Chart n) :=
  G t (-stepVector i t + x)

theorem testPair_delta (i : Fin n) (t : ℕ)
    (hf : Continuous (F t)) (hg : Continuous (G t)) (hc : HasCompactSupport (G t)) :
    testPair (delta i F t) (G t) =
    (stepSize t : ℂ)⁻¹ * (testPair (moves i F t) (G t) - testPair (F t) (G t)) := by
  have hs : Continuous (moves i F t) := hf.comp (continuous_const.add continuous_id)
  rw [testPair_sub_left hs hf hg hc]
  unfold testPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [delta,map_mul,map_inv₀,Complex.conj_ofReal,mul_assoc]

theorem testPair_moves (i : Fin n) (F G : ℕ → Chart n → ℂ) (t : ℕ) :
    testPair (moves i F t) (G t) = testPair (F t) (backwards i G t) := by
  unfold testPair
  conv_rhs => rw [← integral_add_left_eq_self _ (stepVector i t)]
  simp only [backwards,moves,neg_add_cancel_left]

theorem testPair_by_parts (i : Fin n) (t : ℕ)
    (hf : Continuous (F t)) (hg : Continuous (G t)) (hc : HasCompactSupport (G t)) :
    testPair (delta i F t) (G t) = -testPair (moves i F t) (delta i G t) := by
  have hs : Continuous (moves i F t) := hf.comp (continuous_const.add continuous_id)
  have ht : Continuous (moves i G t) := hg.comp (continuous_const.add continuous_id)
  have hk : HasCompactSupport (moves i G t) := hc.comp_homeomorph (Homeomorph.addLeft _)
  have he : testPair (moves i F t) (moves i G t) = testPair (F t) (G t) :=
    integral_add_left_eq_self (fun x ↦ conj (F t x) * G t x) (stepVector i t)
  rw [testPair_delta i t hf hg hc,← he,
    testPair_sub hs hg ht (Or.inr ⟨hc,hk⟩)]
  unfold testPair
  rw [← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [delta]
  ring

theorem LocallyNull.pair_delta (hU : IsOpen U) (i : Fin n) (hF : ∀ t,Continuous (F t))
    (hf : LocallyNull U F) (hg : ∀ t, ContDiff ℝ ∞ (G t))
    (hk : K ⊆ U) (hK : IsCompact K) (hs : ∀ t,tsupport (G t) ⊆ K)
    (hb : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → LocalJets U 1 (scaled σ G)) :
    Tendsto (fun t ↦ testPair (EllipticLocal.delta i F t) (G t)) atTop (𝓝 0) := by
  obtain ⟨L,hl,hL,hz⟩ := quotients_supported hU hk hK hs [i]
  have h₁ : FamilyBound L (EllipticLocal.delta i G) := by
    intro σ hσ
    have he : scaled σ (EllipticLocal.delta i G) = EllipticLocal.delta i (scaled σ G) := (quotients_scale [i] σ G).symm
    rw [he]
    exact (LocalJets.difference (F := scaled σ G) hU i
      (fun t ↦ contDiff_const.mul (hg t)) (hb σ hσ) (l := 0) zero_lt_one L hl hL).value
  have h₂ := ((hf.moves hU i L hl hL).pair h₁ (hz.mono fun _ ht y hy ↦ Or.inr (ht y hy))).neg
  rw [neg_zero] at h₂
  exact h₂.congr' (Eventually.of_forall fun t ↦
    (testPair_by_parts i t (hF t) (hg t).continuous
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs t))).symm)

end ANNS.EllipticLocal
