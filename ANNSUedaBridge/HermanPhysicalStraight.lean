module

public import ANNSUedaBridge.HermanPhysicalHeight

/-! # ANNS III.3.11. Ordinary unit steps inside the physical chart. -/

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
theorem PeriodData.physical_flat (a : PeriodData A d r F J)
    (i : -1/1000 ≤ z.re) (j : z.re+1 ≤ A+1/1000) (h : z ∈ band 2) :
    quotientLift A d F J (physicalAngle A d J z) = physicalAngle A d J (z+1) := by
  have b : z.re ∈ Icc (-1/1000) (A+1/1000) := ⟨i,by linarith⟩
  have c := small_window b h
  have v := (a.window_inverse b h).2
  have r := abs_le.mp (a.window_horizontal c)
  have p : invFun J z ∈ straightRegion A d := by
    have y : |(invFun J z).im| ≤ 3 := v
    exact ⟨by linarith,by linarith,Or.inl (Or.inl (by linarith [a.tall]))⟩
  rw [physicalAngle,a.angle_update (Or.inl p) v,advance_straight p,straight,
    a.window_back c,physicalAngle]
end Herman
end
end ANNS.ChapterIII.Dynamics
