module

public import ANNSUedaBridge.HermanPairFactor

/-! # ANNS III.3.11. The rotation number of the quotient is the next Gauss tail. -/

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
def Circuit.factor (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n) : CircleDeg1Lift :=
  ⟨⟨_,exchangeFactor_mono H A x l⟩,c.factor_period a l⟩

theorem Circuit.factor_step (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n) (t : ℝ) :
    c.factor a l ((exchange a (c.return_commute n (n+1) x):CircleDeg1Lift) t) =
      c.factor a l t + alpha θ (n+1) := by
  change exchangeFactor H A x (signedError θ n) _ =
    exchangeFactor H A x (signedError θ n) t + _
  rw [exchanged,exchangeFactor,exchangeFactor,neg_neg,A.symm_apply_apply,c.base_factor,
    signedError_ratio c.irr n]
  field_simp
  ring

theorem Circuit.exchange_number (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n) :
    (exchange a (c.return_commute n (n+1) x):CircleDeg1Lift).translationNumber = alpha θ (n+1) := by
  have h : Semiconj (c.factor a l) (exchange a (c.return_commute n (n+1) x):CircleDeg1Lift)
      (rigid (alpha θ (n+1)):CircleDeg1Lift) := by
    intro y
    rw [c.factor_step a l,rigid_apply,add_comm]
  exact (translationNumber_eq_of_semiconj h).trans (translationNumber_translate _)
end Herman
end
end ANNS.ChapterIII.Dynamics
