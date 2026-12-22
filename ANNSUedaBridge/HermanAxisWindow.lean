module

public import ANNSUedaBridge.HermanAxisRecovery

/-! # ANNS III.3.11. Matching the order isomorphism with the physical angle. -/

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
def physicalSegment (A : ℝ) (J : ℂ → ℂ) :=
  Icc (axisInterval A J 0) (axisInterval A J 1)

variable {P Q : ℝ ≃o ℝ}

theorem segment_param (u : EqOn P.symm (axisInterval A J) (Icc 0 1))
    (i : t ∈ physicalSegment A J) : P t ∈ Icc (0:ℝ) 1 := by
  rw [physicalSegment,← u (left_mem_Icc.mpr zero_le_one),
    ← u (right_mem_Icc.mpr zero_le_one)] at i
  exact ⟨by simpa using P.monotone i.1,by simpa using P.monotone i.2⟩

theorem PeriodData.axis_match (a : PeriodData A d r F J)
    (u : EqOn P.symm (axisInterval A J) (Icc 0 1))
    (v : EqOn Q.symm (axisInterval A (discAngle A d)) (Icc 0 1))
    (i : t ∈ physicalSegment A J) :
    physicalAngle A d J t = ↑((P.trans Q.symm) t) := by
  have h := segment_param u i
  have b := a.axis_recover h
  rw [← u h,P.symm_apply_apply,← v h] at b
  exact b
end Herman
end
end ANNS.ChapterIII.Dynamics
