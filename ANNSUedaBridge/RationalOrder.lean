module

public import ANNSUedaBridge.SingularObstruction
public import ANNS.ChapterIII.CircleExteriorTrace

/-! # ANNS III.3.11. The analytic sine family has infinite order at every parameter. -/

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
namespace SingularAngle
open CircleDeg1Lift
variable {t θ : ℝ} {n q : ℕ} {g : Circle → Circle}
variable {k : Circle ≃ₜ Circle} {μ : Circle}

theorem no_positive_order (t : ℝ) (p : 0 < n) :
    (⇑(unitCircleHomeomorph (diffeo t)))^[n] ≠ id := by
  intro h
  have he : unitCircleMap (lift t ^ n) = unitCircleMap 1 := by
    funext z
    obtain ⟨x,rfl⟩ := unitCircleEquiv.surjective z
    have a := unitCircleMap_iterate (lift t) n x
    change (⇑(unitCircleHomeomorph (diffeo t)))^[n] _ = _ at a
    rw [h,id_eq, ← circleMap_pow] at a
    simpa [unitCircleMap] using a.symm
  have hc : Continuous (lift t ^ n : CircleDeg1Lift) := by
    rw [coe_pow]
    exact (lift_continuous t).iterate n
  obtain ⟨m,hm⟩ := (circleMap_eq_iff_integer_shift hc (show Continuous (1 : CircleDeg1Lift)
    from continuous_id)).mp (unitCircleMap_injective_on_circleMaps he)
  apply (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num))
  apply (finite_periodic t m p).subset
  intro x hx
  refine ⟨hx,?_⟩
  rw [← coe_pow]
  exact hm x

theorem rigid_iterate (μ z : Circle) (n : ℕ) :
    (fun x => μ * x)^[n] z = μ^n * z := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,pow_succ',mul_assoc]

theorem rigid_periodic (a : ∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt g n z)
    {e : Circle → Circle} (i : Injective e) (c : Semiconj e g (fun x => μ * x)) :
    ∃ n : ℕ, 0 < n ∧ g^[n] = id := by
  obtain ⟨r,p,x,hx⟩ := a
  have w (z : Circle) : e (g^[r] z) = μ^r * e z :=
    (c.iterate_right r z).trans (rigid_iterate _ _ _)
  have v := w x
  rw [show g^[r] x = x from hx] at v
  have m : μ^r = 1 := mul_right_cancel (v.symm.trans (one_mul (e x)).symm)
  refine ⟨r,p,funext fun z => i ?_⟩
  rw [w,m,one_mul,id_eq]

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
