module

public import ANNSUedaBridge.HermanStripClasses

/-! # ANNS III.3.11. The strip stability criterion on the original circle, including rational rotations. -/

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

variable {g : Circle ≃ₜ Circle}

theorem circle_rotation (b : RotationConjugate V θ)
    (h : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) : AnalyticRotation g θ := by
  obtain ⟨k,_,_,a,_,j,d,e⟩ := b.extensions h
  exact ⟨k,a,Collar.analytic_of_extensions j d a,e⟩

theorem strip_criterion (p : 0 < R)
    (hol : DifferentiableOn ℂ F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (h : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    (∃ t : ℝ, Traps V F t R) ↔ AnalyticRotation g (V:CircleDeg1Lift).translationNumber := by
  rw [trapping_iff p hol e]
  exact ⟨fun k => circle_rotation k h,fun k => k.lift h⟩

theorem analyticRotation_iff (p : 0 < R)
    (hol : DifferentiableOn ℂ F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (h : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    (∃ θ, AnalyticRotation g θ) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, MapsTo (F^[n]) (strip t) (strip R) := by
  constructor
  · rintro ⟨_,k⟩
    obtain ⟨s,a⟩ := traps_of_rotation (k.lift h) p hol e
    exact ⟨s,a.inner,a.stay⟩
  rintro ⟨t,b,m⟩
  exact ⟨_,(strip_criterion p hol e h).mp ⟨t,b,p,e,hol,m⟩⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
