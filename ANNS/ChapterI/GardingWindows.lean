module

public import ANNS.ChapterI.GardingAbsorption

/-! # Choosing neighborhoods that admit the balanced estimate for any smooth extension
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


def HasGardingBound (A : Coefficients n r (2*m)) (K : Set (Chart n)) (D : ℝ) : Prop :=
  ∀ B : Coefficients n r (2*m),(∀ z a b,ContDiff ℝ ∞ (fun y ↦ B z y a b)) →
    (∀ z, EqOn (A z) (B z) K) → BalancedBound B K D

theorem garding_neighborhood (hm : 0 < m) (h : StrongAt A x)
    (hc : ∀ a z, ContinuousAt (fun y ↦ entry A y a z) x) :
    ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ ∃ D : ℝ,0 < D ∧
      ∀ K ⊆ W,HasGardingBound A K D := by
  obtain ⟨D,hD,hf⟩ := frozen_garding hm h
  let δ := (2*(r:ℝ)*Fintype.card (TopIndex n r (2*m))*D+1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 2*(r:ℝ)*Fintype.card (TopIndex n r (2*m))*D*δ ≤ 1 := by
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
  refine ⟨W,hw,hx,2*D,by positivity,?_⟩
  intro K hk B hB he
  apply balanced_absorb hm h hD hδ hs hf _ (fun a z ↦ (hB ⟨Fin.last _,z.1⟩ a z.2).continuous)
  intro y hy a z
  unfold entry
  rw [← he _ hy]
  exact hW (hk hy) a z

end ANNS.EllipticLocal
