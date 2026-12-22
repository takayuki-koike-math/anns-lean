module

public import ANNSUedaBridge.SingularDenjoy

/-! # ANNS III.3.11. An analytic circle diffeomorphism with a singular conjugacy. -/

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
theorem conjugate {V : CircleDeg1Liftˣ} (h : Factor t V) :
    Semiconj (unitCircleHomeomorph V) (unitCircleHomeomorph (diffeo t))
      (fun z => Circle.exp (2*Real.pi*angle t) * z) :=
  unitCircleMap_semiconjugacy (f := diffeo t) (H := V) rfl h

end SingularAngle

open SingularAngle

/-- III.3.11, first assertion. All angle coordinates are in turns.
Both maps and the rotation number are on the actual unit circle.
The analytic and AC predicates refer to their degree-one lifts. -/
theorem remark_3_11_singular :
    ∃ (F V : CircleDeg1Liftˣ) (θ : ℝ), Irrational θ ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      AnalyticOnNhd ℝ (F : CircleDeg1Lift) univ ∧
      AnalyticOnNhd ℝ (↑F⁻¹ : CircleDeg1Lift) univ ∧
      PreservesUnitOrientation (unitCircleHomeomorph V) ∧
      unitRotationNumber (unitCircleHomeomorph_positive F) = (θ : AddCircle (1:ℝ)) ∧
      Semiconj (unitCircleHomeomorph V) (unitCircleHomeomorph F)
        (fun z => Circle.exp (2*Real.pi*θ) * z) ∧
      (V : CircleDeg1Lift) 0 = 0 ∧
      ¬ AbsolutelyContinuousOnInterval (V : CircleDeg1Lift) 0 1 ∧
      ¬ AbsolutelyContinuousOnInterval (↑V⁻¹ : CircleDeg1Lift) 0 1 := by
  obtain ⟨t,V,ht,hi,h₀,hv,hs,_⟩ := all_intervals zero_lt_one le_rfl le_rfl
  exact ⟨diffeo t,V,angle t,hi,ht,analytic t,inverse_analytic t,unitCircleHomeomorph_positive V,
    unitCircleHomeomorph_rotation _,conjugate hv,h₀,both hs h₀⟩
end
end ANNS.ChapterIII.Dynamics
