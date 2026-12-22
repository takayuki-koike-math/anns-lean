module

public import ANNSUedaBridge.HermanStripCritical

/-! # ANNS III.3.11. A critical point pulls back to every point on its inverse orbit. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem MeanLimit.backward (a : MeanLimit (V:CircleDeg1Lift) f) (x : ℝ) :
    f ((↑V⁻¹:CircleDeg1Lift) x) = f x - (V:CircleDeg1Lift).translationNumber := by
  rw [eq_sub_iff_add_eq,← a.factor,units_apply_inv_apply]

theorem MeanLimit.critical_back (a : MeanLimit (V:CircleDeg1Lift) f)
    (d : Differentiable ℝ (V:CircleDeg1Lift)) (e : deriv f x = 0) :
    deriv f ((↑V⁻¹:CircleDeg1Lift) x) = 0 := by
  have h (y : ℝ) :
      deriv f y = deriv f ((V:CircleDeg1Lift) y) * deriv (V:CircleDeg1Lift) y := by
    rw [← deriv_comp y (a.diff _) (d _),
      show f ∘ (V:CircleDeg1Lift) = fun t => f t + (V:CircleDeg1Lift).translationNumber
        from funext a.factor,deriv_add_const]
  rw [h,units_apply_inv_apply,e,zero_mul]

def priorPoint (V : CircleDeg1Liftˣ) (x : ℝ) (n : ℕ) := ((↑V⁻¹:CircleDeg1Lift)^n) x

theorem prior_succ (V : CircleDeg1Liftˣ) (x : ℝ) (n : ℕ) :
    priorPoint V x (n+1) = (↑V⁻¹:CircleDeg1Lift) (priorPoint V x n) := by
  rw [priorPoint,pow_succ',mul_apply,priorPoint]

theorem MeanLimit.prior (a : MeanLimit (V:CircleDeg1Lift) f) (x : ℝ) (n : ℕ) :
    f (priorPoint V x n) = f x - n * (V:CircleDeg1Lift).translationNumber := by
  induction n with
  | zero => simp [priorPoint]
  | succ n ih =>
    rw [prior_succ,a.backward,ih,Nat.cast_succ]
    ring

theorem MeanLimit.prior_deriv (a : MeanLimit (V:CircleDeg1Lift) f)
    (d : Differentiable ℝ (V:CircleDeg1Lift)) (e : deriv f x = 0) (n : ℕ) :
    deriv f (priorPoint V x n) = 0 := by
  induction n with
  | zero => exact e
  | succ n ih => exact (prior_succ V x n).symm ▸ a.critical_back d ih

end Herman
end
end ANNS.ChapterIII.Dynamics
