module

public import ANNS.ChapterI.EllipticPerturbation

/-! # ANNS I.8.29 — the local estimate for variable principal matrices

Around every elliptic point we construct an open neighborhood on which
the oscillation term can be absorbed. The estimate is simultaneous for
all supports in this neighborhood and all test vectors.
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

variable {n r m : ℕ}

theorem absorb {A : Coefficients n r m} {x : Chart n} {K : Set (Chart n)}
    {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hs : 2*D*r*δ ≤ 1)
    (hfrozen : ∀ f : Fin r → Cut n, topNorm m f ≤ D * ∑ a, ‖frozen A x f a‖)
    (ho : Oscillation A x K δ) : TopControlled A K (2*D) := by
  intro f g hf hg
  have ht := (hfrozen f).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ ↦ variation_bound hδ.le ho f a (g a) hf (hg a)) hD.le)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have he := mul_le_mul_of_nonneg_right hs (topNorm_nonneg m f)
  linarith only [ht,he]

theorem principal_neighborhood {A : Coefficients n r m} {x : Chart n}
    (hm : 0 < m) (h : EllipticAt A x)
    (hc : ∀ a z, ContinuousAt (fun y ↦ entry A y a z) x) :
    ∃ W : Set (Chart n), IsOpen W ∧ x ∈ W ∧ ∃ D : ℝ, 0 < D ∧
      ∀ K ⊆ W, TopControlled A K D := by
  obtain ⟨D,hD,hf⟩ := frozen_estimate hm h
  let δ := (2*D*r+1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 2*D*r*δ ≤ 1 := by
    unfold δ
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have he : ∀ᶠ y in 𝓝 x, ∀ a z, ‖entry A x a z - entry A y a z‖ ≤ δ := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro z
    have ht : ContinuousAt (fun y ↦ ‖entry A x a z - entry A y a z‖) x :=
      (continuousAt_const.sub (hc a z)).norm
    exact (ht.eventually (gt_mem_nhds (by simpa using hδ : ‖entry A x a z -
      entry A x a z‖ < δ))).mono fun _ hy ↦ hy.le
  obtain ⟨W,hW,hw,hx⟩ := mem_nhds_iff.mp he
  exact ⟨W,hw,hx,2*D,by positivity,fun _ hK ↦ absorb hD hδ hs hf
    (fun y hy ↦ hW (hK hy))⟩

end ANNS.EllipticLocal
