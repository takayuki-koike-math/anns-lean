module

public import ANNS.ChapterI.EllipticSystemCommutator
public import ANNS.ChapterI.EllipticWordJets

/-! # Vanishing of the highest derivatives on one elliptic chart

The derivative of the weighted output is compared to the principal
operator on the weighted derivative. No smooth extension of the raw
section past the chart boundary is required.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n r m k l : ℕ} {K U : Set (Chart n)} {A : Coefficients n r m}
    {F : Fin r → ℕ → Chart n → ℂ} {c : Chart n → ℂ}

theorem TopControlled.tendsto {D : ℝ} (h : TopControlled A K D)
    (f : ℕ → Fin r → Cut n) (hf : ∀ t b, tsupport (f t b).val.val ⊆ K)
    (hv : ∀ a, Vanishes K (fun t ↦ principal A (fun b ↦ (f t b).val.val) a))
    (α : MultiIndex n m) (b : Fin r) :
    Tendsto (fun t ↦ ‖jet α (f t b)‖) atTop (𝓝 0) := by
  unfold Vanishes at hv
  choose g hg hg' using hv
  have h₁ : Tendsto (fun t ↦ ∑ a, ‖g a t‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ ↦ hg a)
  have h₂ : Tendsto (fun t ↦ D * ∑ a, ‖g a t‖) atTop (𝓝 0) := by simpa using h₁.const_mul D
  apply squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) _ h₂
  filter_upwards [eventually_all.mpr hg'] with t hgt
  exact (Finset.single_le_sum (f := fun z : TopIndex n r m ↦ ‖jet z.1 (f t z.2)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (α,b))).trans
    (h (f t) (fun a ↦ g a t) (hf t) hgt)

theorem local_top_tendsto (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K)
    (hA : ∀ z a b, ContDiffOn ℝ ∞ (fun x ↦ A z x a b) U)
    (hc : ContDiffOn ℝ ∞ c U) (hf : ∀ b,NullJets U K l (F b))
    (hOut : ∀ a, NullJets U K k (fun t y ↦ c y * applyOperator A (fun z b ↦ F b t z) y a))
    {D : ℝ} (h : TopControlled A K D)
    (u : ℕ → Fin r → Cut n) (hu : ∀ t b,tsupport (u t b).val.val ⊆ K)
    (he : ∀ t b, EqOn (u t b).val.val (fun y ↦ c y * F b t y) U)
    {j : ℕ} (hj : j = k+m) (hl : k+m ≤ l+1) (α : MultiIndex n j) (b : Fin r) :
    Tendsto (fun t ↦ ‖jet α (u t b)‖) atTop (𝓝 0) := by
  obtain ⟨β,w,hw,hβ⟩ := split_jet α (m := m) (by omega)
  simp_rw [hβ]
  refine h.tendsto (fun t a ↦ wordCut w (u t a)) (fun t a ↦
    (diff_support w _).trans (hu t a)) ?_ β b
  intro a
  have h₁ := (hOut a).small w (by omega)
  have h₂ := system_commutator hU hs hK hA hc hf w (by omega) a
  refine (h₁.sub h₂).congr ?_
  intro t y hy
  dsimp only
  rw [sub_sub_cancel]
  unfold principal
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg (_ * ·)
  exact diff_congr hU (diff_congr hU (he t z.2) w).symm (canonicalWord z.1) (hs hy)

end ANNS.EllipticLocal
