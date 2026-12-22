module

public import ANNSUedaBridge.ExteriorCover
public import ANNSUedaBridge.ExteriorBranch

/-! # ANNS III.3.11. The normalization of a univalent annular map determines its univalent lift. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem RingExtension.wide (p : 0 < r)
    (d : RingExtension g G (Real.exp (2*Real.pi*(r+1))))
    (num : (V:CircleDeg1Lift).translationNumber = θ)
    (q : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    ∃ H : ℂ → ℂ, Wide V H θ r := by
  obtain ⟨H,hol,u,v⟩ := d.log_lift (by linarith : 0 < r+1) q
  have j (z : ℂ) (hz : z ∈ band r) : |z.im| < r+1 :=
    (show |z.im| ≤ r from hz).trans_lt (by linarith)
  have a : AnalyticOnNhd ℂ H (band r) := fun z hz => hol z (j z hz)
  refine ⟨H,p,a,?_,u,num⟩
  intro z hz w hw e
  have y : turn z = turn w := by
    rw [turn_formula,turn_formula]
    apply d.inj (exp_turn_band _ (j z hz)) (exp_turn_band _ (j w hw))
    rw [← v z (j z hz),← v w (j w hw),e]
  obtain ⟨m,hm⟩ := turn_equal y
  have a₁ := lift_period p.le a _ u
  have h₁ : Periodic (fun x : ℝ => H (w+x) - (w+x)) 1 := by
    intro x
    dsimp only
    rw [ofReal_add,ofReal_one,← add_assoc,a₁ _ (shifted hw x)]
    abel
  have b : H z - z = H w - w := by
    rw [hm]
    simpa using h₁.int_mul m 0
  rw [e] at b
  exact sub_right_inj.mp b

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
