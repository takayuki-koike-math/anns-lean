module

public import ANNSUedaBridge.HermanAngleTurn

/-! # ANNS III.3.11. Reality of the angular chart along the entire real axis. -/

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
theorem weight_conj (A d x : ℝ) : discWeight A d (-↑x) = conj (discWeight A d x) := by
  rw [discWeight,discWeight,map_mul,conj_ofReal,periodExp,periodExp,turn_formula,
    turn_formula,← Complex.exp_conj,map_mul,map_mul,map_mul,map_div₀,conj_I,conj_ofReal,
    conj_ofReal,conj_ofReal,map_ofNat]
  rw [neg_div,mul_neg,mul_neg,neg_mul]

theorem Spacious.angle_real (a : Spacious A d r) (x : ℝ) :
    conj (discAngle A d x) = discAngle A d x := by
  have j := a.weight_slit (real_mem (by norm_num : (0:ℝ) ≤ 4) x)
  rw [discAngle,correctionAngle,correctionAngle,angleLog,angleLog,weight_conj,
    show 1-conj (discWeight A d x) = conj (1-discWeight A d x) by rw [map_sub,map_one],
    Complex.log_conj _ (slitPlane_arg_ne_pi j)]
  simp only [map_sub,map_add,map_div₀,map_mul,map_ofNat,conj_ofReal,conj_I,
    starRingEnd_self_apply,mul_neg,div_neg]
  abel

theorem Spacious.angle_im (a : Spacious A d r) (x : ℝ) :
    (discAngle A d x).im = 0 := conj_eq_iff_im.mp (a.angle_real x)
end Herman
end
end ANNS.ChapterIII.Dynamics
