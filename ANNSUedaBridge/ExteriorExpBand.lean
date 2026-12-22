module

public import ANNSUedaBridge.ExteriorLogLift

/-! # ANNS III.3.11. Exponential coordinates send a strip into the required round annulus. -/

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

theorem exp_turn_band (r : ℝ) (hz : |z.im| < r) :
    Complex.exp ((2*Real.pi*I)*z) ∈
      annulus (Real.exp (2*Real.pi*r))⁻¹ (Real.exp (2*Real.pi*r)) := by
  have b : ((2*Real.pi*I)*z).re = -(2 * Real.pi) * z.im := by
    simp [mul_re,mul_im]
  rw [annulus,mem_ofPred_eq,norm_exp,b,← Real.exp_neg,Real.exp_lt_exp,Real.exp_lt_exp]
  obtain ⟨l,u⟩ := abs_lt.mp hz
  constructor
  · rw [neg_mul,neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left u (by positivity)
  · have a := mul_lt_mul_of_pos_left l (by positivity : 0 < 2*Real.pi)
    linarith

theorem ring_width_pos (p : 0 < r) : 1 < Real.exp (2*Real.pi*r) :=
  Real.one_lt_exp_iff.mpr (by positivity)

theorem ring_proj (x : ℝ) :
    Complex.exp ((2*Real.pi*I)*x) = (Circle.exp (2*Real.pi*x):ℂ) := by
  rw [Circle.coe_exp]
  push_cast
  congr 1
  ring

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
