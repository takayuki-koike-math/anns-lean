module

public import ANNSUedaBridge.ExteriorSchwarz

/-! # ANNS III.3.11. A containing ball controls all exterior coordinates. -/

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

/-- Schwarz on the inverse exterior map in reciprocal coordinates. The
bound does not require a choice of rotation at infinity. -/
theorem exterior_size (hh : Perez.ExteriorHolomorphic K h) (p : 0 < δ)
    (s : K ⊆ closedBall 0 δ) (a : 1 < ‖z‖) : ‖h z‖ ≤ δ * ‖z‖ := by
  rcases le_or_gt ‖h z‖ δ with u|u
  · exact u.trans (le_mul_of_one_le_right p.le a.le)
  · have t := exterior_inverse_lower hh p s u
    rwa [h.left_inv (hh.toExterior.source_iff.mpr a)] at t

theorem exterior_size_band (hh : Perez.ExteriorHolomorphic K h) (p : 0 < δ)
    (s : K ⊆ closedBall 0 δ) (b : δ * r ≤ R) (a : 1 < ‖z‖) (m : ‖z‖ < r) :
    h z ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((exterior_size hh p s a).trans_lt
    ((mul_lt_mul_of_pos_left m p).trans_le b))

/-- An arbitrary target exterior width r is obtained by decreasing the size
of the invariant set. -/
theorem exterior_scale (q : 1 < r) (u : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ δ * r ≤ R := by
  have t := zero_lt_one.trans q
  exact ⟨R/r,by positivity,div_lt_self u q,(div_mul_cancel₀ R t.ne').le⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
