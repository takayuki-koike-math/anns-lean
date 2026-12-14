module

public import ANNS.ChapterI.GardingLowerFamily

/-! # The two errors in moving derivatives across a cutoff and a coefficient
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

variable {K : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {c a : Chart n → ℂ}
    {p q : List (Fin n)}

theorem testPair_compact_sub {f g h : Chart n → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hs : HasCompactSupport f) (ht : HasCompactSupport g) :
    testPair f h - testPair g h = testPair (fun y ↦ f y - g y) h := by
  unfold testPair
  simp only [map_sub,sub_mul]
  exact (integral_sub (test_integrable hf hh (Or.inl hs))
    (test_integrable hg hh (Or.inl ht))).symm

theorem compact_diff {f : Chart n → ℂ} (hK : IsCompact K) (hf : tsupport f ⊆ K)
    (w : List (Fin n)) : HasCompactSupport (diff w f) :=
  hK.of_isClosed_subset (isClosed_tsupport _) ((diff_support w f).trans hf)

theorem diff_outside {f : Chart n → ℂ} (hf : tsupport f ⊆ K)
    (w : List (Fin n)) {y : Chart n} (hy : y ∉ K) : diff w f y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf (diff_support w f h)))

theorem shift_coefficient (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a)
    (hp : p.length ≤ m) (hq : q.length ≤ m) :
    Tendsto (fun t ↦ testPair (diff p (fun y ↦ conj (a y) * F t y)) (diff q (G t)) -
      testPair (diff p (F t)) (fun y ↦ a y * diff q (G t) y)) atTop (𝓝 0) := by
  let b := fun y ↦ conj (a y)
  have hb : ContDiff ℝ ∞ b := Complex.conjCLE.contDiff.comp ha
  have hs' (t) : tsupport (fun y ↦ b y * F t y) ⊆ K :=
    tsupport_mul_subset_right.trans (hs t)
  have ht := (hF.commutator hK hb hp).pair (hG.jet_bound hq)
    (Eventually.of_forall fun t y hy ↦ Or.inl (by
      rw [diff_outside (hs' t) p hy,diff_outside (hs t) p hy,mul_zero,sub_zero]))
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [b]
  rw [testPair_mul (diff p (F t)) a (diff q (G t)),testPair_compact_sub
    (diff_smooth_global p (hb.mul (hF.smooth t))).continuous
    (hb.mul (diff_smooth_global p (hF.smooth t))).continuous
    (diff_smooth_global q (hG.smooth t)).continuous
    (compact_diff hK (hs' t) p) (compact_diff hK (hs t) p).mul_left]

theorem shift_weight (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hp : p.length ≤ m) (hq : q.length ≤ m) :
    Tendsto (fun t ↦ testPair (diff p (F t)) (fun y ↦ a y * diff q (fun z ↦ c z * G t z) y) -
      testPair (diff p (F t)) (fun y ↦ a y * c y * diff q (G t) y)) atTop (𝓝 0) := by
  have h := (hG.commutator hK hc hq).mul hK ha.continuous.continuousOn
  have ht := (hF.jet_bound hp).pair_small h
    (Eventually.of_forall fun t _ hy ↦ Or.inl (diff_outside (hs t) p hy))
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [testPair_sub (diff_smooth_global p (hF.smooth t)).continuous
    (ha.mul (diff_smooth_global q (hc.mul (hG.smooth t)))).continuous
    ((ha.mul hc).mul (diff_smooth_global q (hG.smooth t))).continuous
    (Or.inl (compact_diff hK (hs t) p))]
  simp only [mul_sub,mul_assoc]

end ANNS.EllipticLocal
