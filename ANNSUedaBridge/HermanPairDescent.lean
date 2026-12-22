module

public import ANNSUedaBridge.HermanPairRegular

/-! # ANNS III.3.11. Analytic conjugacy descends directly through a pair of returns. -/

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
theorem Circuit.of_smooth (c : Circuit V H θ) (j : SmoothPair H) :
    RotationConjugate V (alpha θ 0) := by
  refine ⟨H⁻¹,j.inv.1,j.inv.2,fun t => ?_⟩
  apply (toOrderIso H).injective
  rw [coe_toOrderIso,c.step,units_apply_inv_apply,units_apply_inv_apply]

/-- No differentiability of the initial real conjugacy is assumed. -/
theorem Circuit.exchange_descend (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n)
    (h : RotationConjugate (exchange a (c.return_commute n (n+1) x)) (alpha θ (n+1))) :
    RotationConjugate V (alpha θ 0) := by
  obtain ⟨D,p,q,t⟩ := h
  obtain ⟨k,e⟩ := factor_rigid (irrational c.irr _) (c.factor_continuous a l)
    (c.factor_step a l) (Q:=D) t
  exact c.of_smooth (factor_smooth a l k (x:=x) (Q:=D) e ⟨p,q⟩)
end Herman
end
end ANNS.ChapterIII.Dynamics
