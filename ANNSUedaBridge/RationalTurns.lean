module

public import ANNSUedaBridge.RationalTrace

/-! # ANNS III.3.11. Rational turns give a periodic point without a conjugacy to a rotation. -/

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
open SingularAngle CircleDeg1Lift

/-- An example for every rational rotation class. Even an injective
intertwining map to a rigid rotation is impossible. -/
theorem remark_3_11_rational (q : ℚ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      unitRotationNumber p = ((q : ℝ) : AddCircle (1:ℝ)) ∧ Collar.RealAnalytic g p ∧
      (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt g n z) ∧
      (∀ n : ℕ, 0 < n → (⇑g)^[n] ≠ id) ∧
      ∀ (μ : Circle) (e : Circle → Circle), Injective e → ¬ Semiconj e g (fun x => μ*x) := by
  obtain ⟨t,ht⟩ := onto angle_continuous (q:ℝ)
  let p := unitCircleHomeomorph_positive (diffeo t)
  have r : unitRotationNumber p = ((q:ℝ):AddCircle (1:ℝ)) := by
    rw [← ht]
    exact unitCircleHomeomorph_rotation _
  have h := (lemma_3_2_unit_periodic p).mpr ⟨q,r⟩
  refine ⟨_,p,r,analytic_of_units (analytic t) (inverse_analytic t),h,
    fun _ => no_positive_order t,?_⟩
  intro μ e i c
  obtain ⟨n,b,a⟩ := rigid_periodic h i c
  exact no_positive_order t b a

/-- The rigid map itself works at every angle, without arithmetic hypotheses. -/
theorem remark_3_11_rigid (θ : ℝ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      unitRotationNumber p = (θ : AddCircle (1:ℝ)) ∧ Collar.RealAnalytic g p ∧
      Semiconj id g (fun z => Circle.exp (2*Real.pi*θ)*z) := by
  let F := CircleDeg1Lift.translate (Multiplicative.ofAdd θ)
  refine ⟨unitCircleHomeomorph F,unitCircleHomeomorph_positive F,
    (unitCircleHomeomorph_rotation F).trans (lemma_3_2_rotation_translation θ),
    analytic_of_units ?_ ?_,?_⟩
  · intro x _
    exact analyticAt_const.add analyticAt_id
  · intro x _
    exact analyticAt_const.add analyticAt_id
  · intro z
    obtain ⟨x,rfl⟩ := unitCircleEquiv.surjective z
    rw [← coe_turn x,unitCircleEquiv_coe]
    change unitCircleMap F _ = _
    rw [unitCircleMap_projection]
    change Circle.exp (2 * Real.pi * (θ + turn x)) = _
    rw [mul_add,Circle.exp_add]
    rfl

end
end ANNS.ChapterIII.Dynamics
