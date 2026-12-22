module

public import ANNSUedaBridge.SingularCircle

/-! # ANNS III.3.11. Lifting arbitrary circle semiconjugacies without fixing the angular representative. -/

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
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

theorem factor_of_projected {θ : ℝ} (hc : Continuous H)
    (he : Semiconj (unitCircleMap H) (unitCircleHomeomorph (diffeo t))
      (fun z => Circle.exp (2*Real.pi*θ) * z)) : Factor t H := by
  let R : CircleDeg1Lift := translate (Multiplicative.ofAdd θ)
  have hR : unitCircleMap R = fun z => Circle.exp (2*Real.pi*θ) * z := by
    funext z
    obtain ⟨x,rfl⟩ := unitCircleEquiv.surjective z
    rw [← coe_turn x,unitCircleEquiv_coe,unitCircleMap_projection]
    change Circle.exp (2*Real.pi*(θ+turn x)) = _
    rw [mul_add,Circle.exp_add]
  have e : unitCircleMap (H*lift t) = unitCircleMap (R*H) := by
    rw [unitCircleMap_mul,unitCircleMap_mul,hR]
    exact funext he
  have h₁ : Continuous (H*lift t : CircleDeg1Lift) := hc.comp (lift_continuous t)
  have h₂ : Continuous (R*H : CircleDeg1Lift) := continuous_const.add hc
  obtain ⟨m,hm⟩ := (circleMap_eq_iff_integer_shift h₁ h₂).mp
    (unitCircleMap_injective_on_circleMaps e)
  let G : CircleDeg1Lift := translate (Multiplicative.ofAdd (θ+m))
  have w : Semiconj H (lift t) G := by
    intro x
    have d : H (lift t x) = θ+H x+m := hm x
    change H (lift t x) = θ+m+H x
    linarith
  have h₃ : angle t = θ+m :=
    (translationNumber_eq_of_semiconj w).trans (translationNumber_translate _)
  intro x
  rw [h₃,add_comm]
  exact w x

theorem canonical_analytic (F : CircleDeg1Liftˣ)
    (ha : AnalyticOnNhd ℝ (F : CircleDeg1Lift) univ) :
    AnalyticOnNhd ℝ (unitOrientationLift (unitCircleHomeomorph_positive F) : CircleDeg1Lift)
      univ := by
  let G := unitOrientationLift (unitCircleHomeomorph_positive F)
  have e : unitCircleMap G = unitCircleMap F :=
    unitOrientationLift_projects (unitCircleHomeomorph_positive F)
  obtain ⟨m,hm⟩ := (circleMap_eq_iff_integer_shift
    (toOrderIso G).continuous (toOrderIso F).continuous).mp
    (unitCircleMap_injective_on_circleMaps e)
  change AnalyticOnNhd ℝ (G : CircleDeg1Lift) univ
  rw [show ⇑(G : CircleDeg1Lift) = fun x => (F:CircleDeg1Lift) x + m from funext hm]
  exact fun x hx => (ha x hx).add analyticAt_const

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
