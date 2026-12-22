module

public import ANNSUedaBridge.HermanStripNecessary

/-! # ANNS III.3.11. The circle conjugacy lifts with exactly the translation number of the chosen lift. -/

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
variable {H J : ℂ → ℂ}

def AnalyticRotation (g : Circle ≃ₜ Circle) (θ : ℝ) : Prop :=
  ∃ k : Circle ≃ₜ Circle, ∃ u : PreservesUnitOrientation k, Collar.RealAnalytic k u ∧
    ∀ z, g (k z) = k (point θ * z)

variable {g : Circle ≃ₜ Circle}

theorem same_class_shift (L V : CircleDeg1Liftˣ)
    (h : ∀ x : ℝ, point ((L:CircleDeg1Lift) x) = point ((V:CircleDeg1Lift) x)) :
    ∃ m : ℤ, ∀ x : ℝ, (L:CircleDeg1Lift) x = (V:CircleDeg1Lift) x + m := by
  apply (circleMap_eq_iff_integer_shift (show Continuous (L:CircleDeg1Lift)
    from (toOrderIso L).continuous) (show Continuous (V:CircleDeg1Lift)
    from (toOrderIso V).continuous)).mp
  apply unitCircleMap_injective_on_circleMaps
  funext z
  obtain ⟨x,rfl⟩ := all_points z
  change unitCircleHomeomorph L _ = unitCircleHomeomorph V _
  rw [point_map,point_map,h]

theorem AnalyticRotation.lift (p : AnalyticRotation g θ)
    (h : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  obtain ⟨k,u,d,c⟩ := p
  let L := unitOrientationLift u
  have t (x : ℝ) : point ((L:CircleDeg1Lift) x) = k (point x) :=
    unitOrientationLift_projection u x
  obtain ⟨m,e⟩ := same_class_shift (V*L) (L*rigid θ) (by
    intro x
    rw [Units.val_mul,mul_apply,Units.val_mul,mul_apply,rigid_apply,← h,t,c,t,← point_add,
      add_comm θ])
  have a : RotationConjugate V (θ+m) := by
    refine ⟨L,fun x _ => d.1 x,fun x _ => d.2 x,?_⟩
    intro x
    rw [← add_assoc,map_add_int,add_comm x]
    exact e x
  rw [conjugacy_number a]
  exact a

end Herman
end
end ANNS.ChapterIII.Dynamics
