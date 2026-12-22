module

public import ANNSUedaBridge.ExteriorLog

/-! # ANNS III.3.11. An analytic logarithmic lift with a prescribed real trace. -/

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

variable {U : Set ℂ} {c : ℂ}

theorem logarithmic_lift (a : IsSimplyConnected U) (b : IsOpen U)
    (p : AnalyticOnNhd ℂ G U) (v : ∀ z ∈ U, G z ≠ 0)
    (m : ∀ x : ℝ, (x:ℂ) ∈ U) (q : c ≠ 0)
    (e : ∀ x : ℝ, G x = Complex.exp (c*((V:CircleDeg1Lift) x:ℂ))) :
    ∃ H, AnalyticOnNhd ℂ H U ∧ (∀ x : ℝ, H x = ((V:CircleDeg1Lift) x:ℂ)) ∧
      ∀ z ∈ U, Complex.exp (c*H z) = G z := by
  obtain ⟨F,j,t,u⟩ := analytic_log_at a b p v (m 0) _ (e 0).symm
  have h : Continuous (fun x : ℝ => F x) :=
    j.continuousOn.comp_continuous Complex.continuous_ofReal m
  have l : Continuous (fun x : ℝ => c*((V:CircleDeg1Lift) x:ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (CircleDeg1Lift.toOrderIso V).continuous)
  have y := exp_unique_real h l (fun x => (u x (m x)).trans (e x)) t
  refine ⟨fun z => F z / c,fun _ hz => (j _ hz).div_const,?_,?_⟩
  · intro x
    have t' : F x = c*((V:CircleDeg1Lift) x:ℂ) := congrFun y x
    dsimp only
    rw [t',mul_div_cancel_left₀ _ q]
  · intro z hz
    rw [mul_div_cancel₀ _ q,u z hz]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
