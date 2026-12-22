module

public import ANNS.ChapterIII.PerezCompactum
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Thickening

/-! # ANNS III.3.21. The two sides of the exterior collar

On the finite plane the exterior uniformization is a partial homeomorphism.
Its extension as a homeomorphism fixing infinity means that both maps tend
to infinity at infinity. No extension on the *finite* boundary is used.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Bornology
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}

/-- A map on the complement sends a sufficiently thin exterior collar into
a prescribed neighborhood of the omitted set. No connectedness is needed. -/
theorem thin_collar {A B V : Set ℂ} (ha : IsCompact A) (hs : h.source = Aᶜ)
    (ht : h.target = Bᶜ) (hi : Tendsto h.symm (cobounded ℂ) (cobounded ℂ))
    (ho : IsOpen V) (hb : B ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ thickening δ A, z ∉ A → h z ∈ V := by
  obtain ⟨R,hr⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp ha.isBounded
  let S := h.symm ⁻¹' ball 0 R
  have hS : Bornology.IsBounded S := hi (isBounded_ball (x := (0:ℂ)) (r := R))
  let T := closure S ∩ Vᶜ
  have hk : IsCompact T := hS.isCompact_closure.inter_right ho.isClosed_compl
  have hT : T ⊆ h.target := by
    rw [ht]
    exact inter_subset_right.trans (compl_subset_compl.mpr hb)
  have hc := hk.image_of_continuousOn (h.symm.continuousOn.mono hT)
  have hd : A ⊆ (h.symm '' T)ᶜ := by
    rintro _ hz ⟨x,hx,rfl⟩
    have hx' : h.symm x ∈ h.source := h.map_target (hT hx)
    rw [hs] at hx'
    exact hx' hz
  obtain ⟨δ,hδ,hd'⟩ := ha.exists_thickening_subset_open
    (isOpen_ball.inter hc.isClosed.isOpen_compl) (subset_inter hr hd)
  refine ⟨δ,hδ,fun z hz hn => ?_⟩
  have hzs : z ∈ h.source := by rw [hs];exact hn
  by_contra he
  have hx : h z ∈ S := by
    change h.symm (h z) ∈ ball 0 R
    rw [h.left_inv hzs]
    exact (hd' hz).1
  exact (hd' hz).2 ⟨h z,⟨subset_closure hx,he⟩,h.left_inv hzs⟩

/-- Topological data of (263), including the value and inverse value at ∞. -/
structure Exterior (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) : Prop where
  source : h.source = (closedBall (0 : ℂ) 1)ᶜ
  target : h.target = Kᶜ
  infinity : Tendsto h (cobounded ℂ) (cobounded ℂ)
  inverse_infinity : Tendsto h.symm (cobounded ℂ) (cobounded ℂ)

namespace Exterior

theorem source_iff (hh : Exterior K h) {z : ℂ} : z ∈ h.source ↔ 1 < ‖z‖ := by
  rw [hh.source,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]

theorem avoids (hh : Exterior K h) {z : ℂ} (hz : 1 < ‖z‖) : h z ∉ K := by
  have hx := h.map_source (hh.source_iff.mpr hz)
  rwa [hh.target] at hx

theorem inverse_outside (hh : Exterior K h) {z : ℂ} (hz : z ∉ K) :
    1 < ‖h.symm z‖ := hh.source_iff.mp (h.map_target (by rw [hh.target];exact hz))

theorem outer_collar (hh : Exterior K h) {V : Set ℂ} (ho : IsOpen V) (hs : K ⊆ V) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → h z ∈ V := by
  obtain ⟨δ,hδ,ht⟩ := thin_collar (isCompact_closedBall _ _) hh.source hh.target
    hh.inverse_infinity ho hs
  rw [thickening_closedBall hδ zero_le_one] at ht
  refine ⟨δ + 1,by linarith, fun z hz hz' => ht z ?_ ?_⟩
  · rwa [mem_ball,dist_zero_right]
  · rwa [mem_closedBall,dist_zero_right,not_le]

/-- III.3.21(i), uniform approach to the entire compactum. -/
theorem lemma_3_21_i (hh : Exterior K h) (hn : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → infDist (h z) K < ε := by
  obtain ⟨r,hr,ht⟩ := hh.outer_collar isOpen_thickening (self_subset_thickening hε _)
  exact ⟨r,hr,fun z hz hz' => (mem_thickening_iff_infDist_lt hn).mp (ht z hz hz')⟩

/-- III.3.21(ii), uniform approach to the unit circle. -/
theorem lemma_3_21_ii (hh : Exterior K h) (hk : IsCompact K) (hn : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∉ K, infDist w K < δ → 1 < ‖h.symm w‖ ∧ ‖h.symm w‖ - 1 < ε := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (ε+1) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨δ,hδ,ht⟩ := thin_collar (h := h.symm) hk hh.target hh.source hh.infinity
    isOpen_ball hsub
  refine ⟨δ,hδ,fun w hw hw' => ⟨hh.inverse_outside hw, ?_⟩⟩
  have hs := ht w ((mem_thickening_iff_infDist_lt hn).mpr hw') hw
  rwa [mem_ball,dist_zero_right,← sub_lt_iff_lt_add] at hs

end Exterior
end ANNS.ChapterIII.Dynamics.Perez