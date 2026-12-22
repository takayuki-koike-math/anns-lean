module

public import ANNSUedaBridge.HermanScaleMobius

/-! # ANNS III.3.11. Only the two exceptional values can fail to have a valid representative. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem periodExp_sub_period (p : 0 < A) (z : ℂ) : periodExp A (z-A) = periodExp A z := by
  simpa [sub_eq_add_neg] using periodExp_period p z (-1)

theorem Spacious.valid (h : Spacious A d r) (i : InAnnulus r w)
    (m : offMarks (markRadius A d) w) :
    ∃ z ∈ branchRegion A d, periodExp A z = discBack (markRadius A d) w := by
  obtain ⟨z,u,v,k⟩ := periodExp_exists h.pos (discBack_ne m)
  refine ⟨z,?_,k⟩
  by_contra p
  rcases missing_near u v p with a|a
  · apply h.avoids i.inv a
    rw [periodExp_sub_period h.pos,k]
    exact discBack_identity m.2 i.ne
  apply h.avoids i.norm a
  rw [periodExp_neg,periodExp_sub_period h.pos,k]
  exact discBack_reverse m

theorem PeriodData.valid_reg (a : PeriodData A d r F J) (i : InAnnulus r w)
    (m : offMarks (markRadius A d) w) :
    AnalyticAt ℂ (cylinderStep A d F J) (discBack (markRadius A d) w) := by
  obtain ⟨z,u,k⟩ := a.valid i m
  rw [← k]
  exact a.step_reg u
end Herman
end
end ANNS.ChapterIII.Dynamics
