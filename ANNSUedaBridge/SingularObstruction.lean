module

public import ANNSUedaBridge.SingularProjection

/-! # ANNS III.3.11. No increasing absolutely continuous semiconjugacy to any rotation. -/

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
theorem obstruction (h : ∀ H, Factor t H → ¬ AbsolutelyContinuousOnInterval H 0 1)
    {θ : ℝ} {η : Circle ≃ₜ Circle} (p : PreservesUnitOrientation η)
    (e : Semiconj η (unitCircleHomeomorph (diffeo t))
      (fun z => Circle.exp (2*Real.pi*θ) * z)) :
    ¬ AbsolutelyContinuousOnInterval (unitOrientationLift p : CircleDeg1Lift) 0 1 := by
  apply h
  apply factor_of_projected (θ := θ) (toOrderIso _).continuous
  rw [unitOrientationLift_projects]
  exact e

end SingularAngle

open SingularAngle

/-- The canonical lift used in III.3.3 is analytic. There is a positive
topological conjugacy, and no positive topological conjugacy to a rigid
rotation has an absolutely continuous canonical lift. -/
theorem remark_3_11_no_ac :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g) (θ : ℝ),
      Irrational θ ∧ unitRotationNumber p = (θ : AddCircle (1:ℝ)) ∧
      AnalyticOnNhd ℝ (unitOrientationLift p : CircleDeg1Lift) univ ∧
      (∃ η : Circle ≃ₜ Circle, PreservesUnitOrientation η ∧
        Semiconj η g (fun z => Circle.exp (2*Real.pi*θ) * z)) ∧
      ∀ (β : ℝ) (η : Circle ≃ₜ Circle) (h : PreservesUnitOrientation η),
        Semiconj η g (fun z => Circle.exp (2*Real.pi*β) * z) →
        ¬ AbsolutelyContinuousOnInterval (unitOrientationLift h : CircleDeg1Lift) 0 1 := by
  obtain ⟨t,V,_,hi,_,hv,_,hn⟩ := all_intervals zero_lt_one le_rfl le_rfl
  exact ⟨_,unitCircleHomeomorph_positive (diffeo t),angle t,hi,unitCircleHomeomorph_rotation _,
    canonical_analytic _ (analytic t),
    ⟨unitCircleHomeomorph V,unitCircleHomeomorph_positive _,conjugate hv⟩,
    fun _ _ h => obstruction hn h⟩
end
end ANNS.ChapterIII.Dynamics
