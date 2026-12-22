module

public import ANNSUedaBridge.ExternalQuadratic

/-! # ANNS III.3.11. Fixing the real representative of the rotation class. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

theorem point_add_int (x : ℝ) (m : ℤ) : point (x+m) = point x := by
  apply Subtype.ext
  change (Circle.exp (2*Real.pi*(x+m)):ℂ) = (Circle.exp (2*Real.pi*x):ℂ)
  rw [← circle,← circle,ofReal_add,ofReal_intCast,turn_int]

theorem lift_at_angle (a : PreservesUnitOrientation g) (b : unitRotationNumber a = θ) :
    ∃ V : CircleDeg1Liftˣ, (V:CircleDeg1Lift).translationNumber = θ ∧
      ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x) := by
  let L := unitOrientationLift a
  let t := (L:CircleDeg1Lift).translationNumber
  have j : ((θ-t : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,sub_eq_zero]
    exact b.symm
  obtain ⟨m,q⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp j
  simp only [zsmul_eq_mul,mul_one] at q
  refine ⟨CircleDeg1Lift.translate (Multiplicative.ofAdd (m:ℝ)) * L,?_,?_⟩
  · rw [Units.val_mul,lemma_3_2_integer_shift]
    change (m:ℝ) + t = θ
    linarith
  · intro x
    have e : g (point x) = point ((L:CircleDeg1Lift) x) :=
      (unitOrientationLift_projection a x).symm
    rw [e,Units.val_mul,CircleDeg1Lift.mul_apply]
    simp [add_comm (m:ℝ),point_add_int]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
