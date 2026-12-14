module

public import ANNS.ChapterI.EllipticTranslatedTests

/-! # First-order test bounds for the lower terms of a localized operator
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


structure FirstTest (K : Set (Chart n)) (G : ℕ → Chart n → ℂ) : Prop where
  smooth : ∀ t,ContDiff ℝ ∞ (G t)
  supported : ∀ t,tsupport (G t) ⊆ K
  bounded : ∀ L,IsCompact L → ∀ σ,Tendsto σ atTop (𝓝 0) → NullJets univ L 1 (scaled σ G)

theorem FirstTest.mul (h : FirstTest K G) {a : Chart n → ℂ} (ha : ContDiff ℝ ∞ a) :
    FirstTest K (fun t y ↦ a y * G t y) where
  smooth t := ha.mul (h.smooth t)
  supported t := tsupport_mul_subset_right.trans (h.supported t)
  bounded L hl σ hs := by
    refine ((h.bounded L hl σ hs).mul isOpen_univ (subset_univ _) hl ha.contDiffOn).congr
      isOpen_univ (subset_univ _) ?_
    exact fun _ _ _ ↦ mul_left_comm _ _ _

theorem TestFamily.first_cut (h : TestFamily 1 G)
    {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) :
    FirstTest (tsupport c) (fun t y ↦ c y * G t y) :=
  ⟨(h.cut hc hs).smooth,fun _ ↦ tsupport_mul_subset_left,
    fun L _ _ hσ ↦ (h.cut hc hs).localize L hσ⟩

theorem TestFamily.first_lower (h : TestFamily m G) (w : List (Fin n)) (hw : w.length < m)
    {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) :
    FirstTest (tsupport c) (fun t ↦ diff w (fun y ↦ c y * G t y)) := by
  have ht := (h.cut hc hs).jet w (l := 1) (by omega)
  exact ⟨ht.smooth,fun t ↦ (diff_support w _).trans tsupport_mul_subset_left,
    fun L _ _ hσ ↦ ht.localize L hσ⟩

theorem TestFamily.first_commutator (h : TestFamily m G) (w : List (Fin n))
    (hw : w.length ≤ m) {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) :
    FirstTest (tsupport c) (fun t y ↦
      diff w (fun x ↦ c x * G t x) y - c y * diff w (G t) y) := by
  refine ⟨fun t ↦ (diff_smooth_global w (hc.mul (h.smooth t))).sub
    (hc.mul (diff_smooth_global w (h.smooth t))),?_,fun L hL ↦ h.commutator w hw hc hL⟩
  intro t
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have hd : y ∉ tsupport (diff w (fun x ↦ c x * G t x)) :=
    fun h ↦ hn (tsupport_mul_subset_left (f := c) (g := G t) (diff_support w _ h))
  exact hy (by simp [image_eq_zero_of_notMem_tsupport hn,image_eq_zero_of_notMem_tsupport hd])

theorem first_pair (hU : IsOpen U) (i : Fin n)
    (hF : ∀ t,ContDiff ℝ ∞ (F t)) (hf : LocallyNull U F)
    (hk : K ⊆ U) (hK : IsCompact K) (h : FirstTest K G) :
    Tendsto (fun t ↦ testPair (delta i F t) (G t)) atTop (𝓝 0) := by
  apply LocallyNull.pair_delta hU i (fun t ↦ (hF t).continuous) hf h.smooth hk hK h.supported
  intro σ hs L _ hl
  have hv := h.bounded L hl σ hs
  exact ⟨fun t ↦ (hv.smooth t).mono (subset_univ _),hv.small⟩

end ANNS.EllipticLocal
