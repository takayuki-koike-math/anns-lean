module

public import ANNSUedaBridge.HermanBranchShared

/-! # ANNS III.3.11. Agreement after a translation by one period. -/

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
theorem PeriodData.offset (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) (j : z+A ∈ crossingRegion A d) :
    crossStep A d F J (z+A) = straight J z+A := by
  have k := j.2.1
  rw [add_re,ofReal_re,add_sub_cancel_right] at k
  have p : |z.re| < 1/16 := abs_lt.mpr (by constructor <;> linarith [i.1])
  have t : z ∈ outerBands d := by simpa [outerBands] using j.2.2
  have y := a.overlap_unit p (outerBands_near t (z:=z) (w:=z) (by simp))
  apply a.crossing_eq_of j
  rw [(a.straight_value i).1,y,add_sub_cancel_right]

theorem short_period_overlap (h : 1 < A) (i : z ∈ crossingRegion A d)
    (j : z+A ∈ crossingRegion A d) : z ∈ straightRegion A d := by
  have k := j.2.1
  rw [add_re,ofReal_re,add_sub_cancel_right] at k
  exact ⟨by linarith [i.1],by linarith,Or.inl i.2.2⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
