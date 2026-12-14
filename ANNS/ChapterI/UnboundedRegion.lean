module

public import ANNS.ChapterI.TwoComponents
public import Mathlib.Analysis.Normed.Module.Connected

/-! # I.8.58. The unique exterior component of a bounded obstacle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

open Metric Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exterior_connected (hd : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedBall (0 : E) r)ᶜ := by
  let f (p : ℝ × E) := p.1 • p.2
  have he : (closedBall (0 : E) r)ᶜ=f '' (Ioi r ×ˢ sphere (0 : E) 1) := by
    ext z
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
    constructor
    · intro hz
      have hp : 0 < ‖z‖ := lt_of_le_of_lt hr hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z),⟨hz,?_⟩,smul_inv_smul₀ hp.ne' _⟩
      change (‖z‖⁻¹ • z) ∈ sphere (0 : E) 1
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      change r<t at ht
      change x ∈ sphere (0 : E) 1 at hx
      rw [mem_sphere,dist_zero_right] at hx
      change r<‖t • x‖
      rwa [norm_smul,hx,mul_one,Real.norm_eq_abs,abs_of_pos (hr.trans_lt ht)]
  rw [he]
  exact (isConnected_Ioi.prod (isConnected_sphere hd 0 zero_le_one)).image f
    (continuous_fst.smul continuous_snd).continuousOn

/-- If the complement has two components then precisely one is unbounded.
This part uses neither smoothness nor a parameterization of the obstacle. -/
theorem inside_outside [Nontrivial E] (hd : 1 < Module.rank ℝ E) {Y : Set E}
    (hy : IsBounded Y) (ht : Nat.card (ConnectedComponents ↥(Yᶜ))=2) :
    ∃ x ∈ Yᶜ,∃ y ∈ Yᶜ, Disjoint (connectedComponentIn Yᶜ x) (connectedComponentIn Yᶜ y) ∧
      Yᶜ=connectedComponentIn Yᶜ x ∪ connectedComponentIn Yᶜ y ∧
      IsBounded (connectedComponentIn Yᶜ x) ∧ ¬ IsBounded (connectedComponentIn Yᶜ y) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hy
  let B := closedBall (0 : E) (max r 0)
  have hb : IsBounded B := isBounded_closedBall
  have hsub : Bᶜ ⊆ Yᶜ := compl_subset_compl.mpr (hr.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hc : IsConnected Bᶜ := exterior_connected hd (le_max_right _ _)
  obtain ⟨z,hz⟩ := hc.nonempty
  have hnb : ¬ IsBounded Bᶜ := fun h ↦ NormedSpace.unbounded_univ ℝ E
    (by simpa only [union_compl_self] using hb.union h)
  have aux {x y : E} (h : z ∈ connectedComponentIn Yᶜ y)
      (hd : Disjoint (connectedComponentIn Yᶜ x) (connectedComponentIn Yᶜ y)) :
      IsBounded (connectedComponentIn Yᶜ x) ∧ ¬ IsBounded (connectedComponentIn Yᶜ y) := by
    have hbig : Bᶜ ⊆ connectedComponentIn Yᶜ y := by
      rw [connectedComponentIn_eq h]
      exact hc.isPreconnected.subset_connectedComponentIn hz hsub
    exact ⟨hb.subset (fun _ hx ↦ Classical.byContradiction fun hn ↦ disjoint_left.mp hd hx (hbig hn)),
      fun h ↦ hnb (h.subset hbig)⟩
  obtain ⟨x,hx,y,hy',hd',he⟩ := split_of_two ht
  rcases he.subset (hsub hz) with h|h
  · exact ⟨y,hy',x,hx,hd'.symm,he.trans (union_comm _ _),aux h hd'.symm⟩
  · exact ⟨x,hx,y,hy',hd',he,aux h hd'⟩

end ANNS.Hypersurface
