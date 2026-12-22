module

public import ANNSUedaBridge.HermanBranchUnique

/-! # ANNS III.3.11. Agreement where no change of representative is required. -/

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
theorem PeriodData.straight_seam (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) (j : z ∈ crossingRegion A d) :
    |(straight J z-A).re| < 1/16 ∧ crossBand d (straight J z-A) := by
  have s := a.straight_size i
  have t := abs_le.mp ((abs_re_le_norm _).trans s)
  simp only [sub_re,add_re,one_re] at t
  refine ⟨?_,?_⟩
  · rw [sub_re,ofReal_re]
    exact abs_lt.mpr (by constructor <;> linarith [i.2.1,j.1])
  have b : z+1-A ∈ outerBands d := by simpa [outerBands] using j.2.2
  apply outerBands_near b
  rw [sub_sub_sub_cancel_right]
  exact s.trans (by norm_num)

theorem PeriodData.same (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) (j : z ∈ crossingRegion A d) :
    crossStep A d F J z = straight J z := by
  obtain ⟨p,q⟩ := a.straight_seam i j
  have b := a.overlap p q
  rw [sub_add_cancel,(a.straight_value i).1] at b
  have s := a.crossing_eq_of j (eq_sub_iff_add_eq.mpr b.symm)
  rwa [sub_add_cancel] at s
end Herman
end
end ANNS.ChapterIII.Dynamics
