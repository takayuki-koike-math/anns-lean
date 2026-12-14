module

public import ANNS.ChapterI.GreeneAffine

/-! # Lower bound on a window with a smooth positive barrier
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

theorem Good.weighted_test (h : P.Good U) (ho : IsOpen U) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ (P.weighted f) :=
  real_smooth_global ho (h.weighted ho hf.contDiffOn) ((P.weighted_support f).trans hs)

theorem weighted_compact (P : Divergence n) (hc : HasCompactSupport f) :
    HasCompactSupport (P.weighted f) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (P.weighted_support f)

theorem Good.weighted_swap (h : P.Good U) (ho : IsOpen U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (ht : tsupport g ⊆ U) :
    (∫ y,P.weighted f y * g y) = ∫ y,f y * P.weighted g y := by
  simp_rw [mul_comm (f _) (P.weighted g _)]
  rw [h.real_green ho hf.contDiffOn hg hd ht,h.real_green ho hg.contDiffOn hf hc hs]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · rw [h.energy_symm hy]
  · have hx : y ∉ tsupport g := fun e ↦ hy (ht e)
    simp [Divergence.energy,fun i ↦ rd_off i hx]

theorem Good.estimate_on (h : P.Good U) (ho : IsOpen U) {w : Chart n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hd : HasCompactSupport w) (ht : tsupport w ⊆ U)
    (hk : K ⊆ U) (hp : ∀ y ∈ K,0 ≤ w y) (hb : ∀ y ∈ K,1 ≤ P.weighted w y)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ y ∈ K,|w y| ≤ c)
    (hf : ContDiff ℝ ∞ f) (hF : HasCompactSupport f) (hs : tsupport f ⊆ K) :
    ‖ltwo volume f‖ ≤ 2 * c * ‖ltwo volume (P.weighted f)‖ := by
  let q := fun y ↦ f y ^ 2
  have hq : ContDiff ℝ ∞ q := hf.pow 2
  have htq : tsupport q ⊆ tsupport f := by
    simp only [q,sq]
    exact tsupport_mul_subset_left
  have hqc : HasCompactSupport q := hF.of_isClosed_subset (isClosed_tsupport _) htq
  have hu := hs.trans hk
  have ha := htq.trans hu
  have hg := h.weighted_test ho hf hu
  have hq' := h.weighted_test ho hq ha
  refine barrier_bound (w := w) (d := P.weighted w) (e := P.weighted q) hc
    (hf.continuous.memLp_of_hasCompactSupport hF)
    (hg.continuous.memLp_of_hasCompactSupport (P.weighted_compact hF))
    ((hw.mul hf).continuous.memLp_of_hasCompactSupport hd.mul_right)
    (fun y hy ↦ hm y (hs (subset_tsupport f hy))) (fun y hy ↦ hb y (hs (subset_tsupport f hy)))
    ?_ (((h.weighted_test ho hw ht).mul hq).continuous.integrable_of_hasCompactSupport hqc.mul_left)
    ((hw.mul hq').continuous.integrable_of_hasCompactSupport hd.mul_right)
    (h.weighted_swap ho hw hd ht hq hqc ha)
  intro y
  by_cases hy : y ∈ tsupport f
  · have hu' := hu hy
    have hh := mul_nonneg (mul_nonneg (hp y (hs hy)) (h.positive y hu').le)
      (h.energy_nonneg hu' f)
    simp only [Divergence.weighted,q,h.delta_sq ho hf.contDiffOn hu']
    linarith
  · have hz : y ∉ tsupport (P.weighted q) := fun he ↦ hy (htq (P.weighted_support q he))
    simp [image_eq_zero_of_notMem_tsupport hz,image_eq_zero_of_notMem_tsupport hy]

end Divergence

end ANNS.GreeneWu
