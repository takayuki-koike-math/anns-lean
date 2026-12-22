module

public import ANNSUedaBridge.HermanFractionTerms

/-! # ANNS III.3.11. The transformed quotient stays near the same rigid multiplier. -/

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
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem term_den_bound (p : ‖z‖ ≤ 1/1000) : 1/2 ≤ ‖1-z‖ := by
  have t := norm_le_norm_sub_add (1:ℂ) z
  rw [norm_one] at t
  linarith

theorem term_den_ne (p : ‖z‖ ≤ 1/1000) : 1-z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (term_den_bound p))

theorem fraction_near (p : ‖z‖ ≤ 1/1000) (q : ‖w‖ ≤ 1/1000)
    (k : ‖μ-η‖ ≤ 1/500) (l : ‖η‖ = 1) :
    ‖(μ+w)/(1-z)-η‖ ≤ 1/100 := by
  rw [div_sub' (term_den_ne p),norm_div,div_le_iff₀
    (norm_pos_iff.mpr (term_den_ne p))]
  rw [show μ+w-(1-z)*η = (μ-η)+w+η*z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,l,one_mul]
  linarith only [norm_add_le (μ-η) w,p,q,k,term_den_bound p]

theorem PeriodData.ratio_near (h : PeriodData A d r F J) (i : InAnnulus r w) :
    ‖rotationRatio A d F J w - periodExp A 1‖ ≤ 1/100 :=
  fraction_near (h.term_small _ i.norm) (h.term_small _ i.inv) (h.factor_near _) (periodExp_one _)
end Herman
end
end ANNS.ChapterIII.Dynamics
