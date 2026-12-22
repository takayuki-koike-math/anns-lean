module

public import ANNSUedaBridge.HermanPairRigid

/-! # ANNS III.3.11. Recovering both directions of the original topological change of variables. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem Circuit.factor_continuous (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n) : Continuous (c.factor a l) := by
  change Continuous (exchangeFactor H A x (signedError θ n))
  exact ((toOrderIso H).continuous.comp
    (continuous_const.add (A.symm.continuous.comp continuous_neg))).neg.div_const _

theorem recover_factor (l : 0 < u) (k : ℝ)
    (e : ∀ t, exchangeFactor H A x u ((Q:CircleDeg1Lift) t) = k+t) (y : ℝ) :
    (H:CircleDeg1Lift) y = -(k + (↑Q⁻¹:CircleDeg1Lift) (-A (y-x)))*u := by
  specialize e ((↑Q⁻¹:CircleDeg1Lift) (-A (y-x)))
  rw [units_apply_inv_apply,exchangeFactor,neg_neg,A.symm_apply_apply,show x+(y-x) = y by ring,
    div_eq_iff l.ne'] at e
  exact neg_eq_iff_eq_neg.mp e |>.trans (neg_mul _ _).symm

theorem recover_inverse (l : 0 < u) (k : ℝ)
    (e : ∀ t, exchangeFactor H A x u ((Q:CircleDeg1Lift) t) = k+t) (y : ℝ) :
    (↑H⁻¹:CircleDeg1Lift) y = x+A.symm (-(Q:CircleDeg1Lift) (-y/u-k)) := by
  apply (toOrderIso H).injective
  rw [coe_toOrderIso,units_apply_inv_apply,recover_factor l k e,add_sub_cancel_left,
    A.apply_symm_apply,neg_neg,units_inv_apply_apply]
  field_simp
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
