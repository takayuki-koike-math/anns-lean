module

public import ANNSUedaBridge.HermanAxisWindow

/-! # ANNS III.3.11. A nonempty overlap with the interval translated by one. -/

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
theorem PeriodData.segment_wide (a : PeriodData A d r F J)
    (b : (V:CircleDeg1Lift).translationNumber = A)
    (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    axisInterval A J 0 < axisInterval A J 1 - 1 := by
  have p := (a.axis_weld f).seam.self_of_nhds
  rw [zero_add] at p
  have e := lt_map_of_int_lt_translationNumber (V:CircleDeg1Lift)
    (show (↑(1:ℤ):ℝ) < (V:CircleDeg1Lift).translationNumber by rw [Int.cast_one,b];exact a.long)
    (axisInterval A J 0)
  rw [Int.cast_one] at e
  exact lt_sub_iff_add_lt.mpr (e.trans_eq p.symm)

theorem PeriodData.unit_overlap (a : PeriodData A d r F J) {P : ℝ ≃o ℝ}
    (u : ∀ x ∈ physicalSegment A J, physicalAngle A d J x = (P x:ℂ))
    (i : t ∈ Ioo (axisInterval A J 0) (axisInterval A J 1 - 1)) :
    quotientLift A d F J (P t) = (P (t+1):ℂ) := by
  have j : t ∈ physicalSegment A J := ⟨i.1.le,by linarith [i.2]⟩
  have k : t+1 ∈ physicalSegment A J := ⟨by linarith [i.1],by linarith [i.2]⟩
  have h := a.axis_range (left_mem_Icc.mpr zero_le_one)
  have e := a.axis_range (right_mem_Icc.mpr zero_le_one)
  rw [← u _ j,← u _ k,ofReal_add,ofReal_one]
  exact a.physical_flat (by rw [ofReal_re];linarith [i.1,h.1])
    (by rw [ofReal_re];linarith [i.2,e.2]) (real_mem (by norm_num) _)
end Herman
end
end ANNS.ChapterIII.Dynamics
