module

public import ANNSUedaBridge.ExteriorReciprocal

/-! # ANNS III.3.11. A Schwarz estimate with the containing radius as the sole constant. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem inverseChart_disk (hh : Perez.ExteriorHolomorphic K h)
    (p : 0 < δ) (s : K ⊆ closedBall 0 δ) :
    DifferentiableOn ℂ (inverseChart h) (ball 0 δ⁻¹) ∧
      MapsTo (inverseChart h) (ball 0 δ⁻¹) (closedBall (inverseChart h 0) 1) := by
  constructor
  · apply (differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0:ℂ) (inv_pos.mpr p))).mp
    refine ⟨?_,inverseChart_limit hh.toExterior⟩
    intro z hz
    exact (inverseChart_analytic hh (inv_out p s hz.1 hz.2) hz.2).differentiableAt.differentiableWithinAt
  intro z hz
  rw [inverseChart_zero,mem_closedBall_zero_iff]
  by_cases v : z = 0
  · simp [v,inverseChart_zero]
  rw [inverseChart,ite_eq_right v,norm_inv]
  exact (inv_lt_one_of_one_lt₀ (hh.toExterior.inverse_outside (inv_out p s hz v))).le

theorem exterior_inverse_lower (hh : Perez.ExteriorHolomorphic K h)
    (p : 0 < δ) (s : K ⊆ closedBall 0 δ) (b : δ < ‖w‖) :
    ‖w‖ ≤ δ * ‖h.symm w‖ := by
  have q := p.trans b
  have j : w ≠ 0 := norm_pos_iff.mp q
  have l : w⁻¹ ∈ ball (0:ℂ) δ⁻¹ := by
    rw [mem_ball_zero_iff,norm_inv]
    exact (inv_lt_inv₀ q p).mpr b
  obtain ⟨a,m⟩ := inverseChart_disk hh p s
  have u := Complex.dist_le_div_mul_dist_of_mapsTo_ball a m l
  rw [inverseChart_zero,dist_zero_right,dist_zero_right,inverseChart,ite_eq_right (inv_ne_zero j),
    inv_inv,norm_inv,norm_inv,one_div,inv_inv] at u
  have v : w ∉ K := fun hw => b.not_ge (mem_closedBall_zero_iff.mp (s hw))
  have o := zero_lt_one.trans (hh.toExterior.inverse_outside v)
  rw [← one_div,← div_eq_mul_inv] at u
  simpa only [one_mul] using (div_le_div_iff₀ o q).mp u

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
