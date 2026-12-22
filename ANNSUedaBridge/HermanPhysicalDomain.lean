module

public import ANNSUedaBridge.HermanPhysicalStraight

/-! # ANNS III.3.11. Real parts in the two end cases of a visit. -/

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
theorem Spacious.unit_interval (a : Spacious A d r) (i : withinUnit z) :
    z.re ∈ Icc (-1/1000) (A+1/1000) :=
  ⟨by linarith [i.1],by linarith [i.2,a.long]⟩

theorem PeriodData.physical_drift (a : PeriodData A d r F J) (h : z ∈ band 2) :
    ‖F z - (z+A)‖ ≤ 1/1000 :=
  (a.control.small z (band_mono (by linarith [a.tall]) h)).trans (by norm_num)

theorem PeriodData.physical_re (a : PeriodData A d r F J) (h : z ∈ band 2) :
    |(F z).re-(z.re+A)| ≤ 1/1000 := by
  simpa only [sub_re,add_re,ofReal_re] using (abs_re_le_norm _).trans (a.physical_drift h)

theorem PeriodData.end_interval (a : PeriodData A d r F J)
    (i : withinUnit z) (h : z ∈ band 2) (j : 1 ≤ (F z).re) :
    (F z-1).re ∈ Icc (-1/1000) (A+1/1000) := by
  rw [sub_re,one_re]
  exact ⟨by linarith,by linarith [i.2,(abs_le.mp (a.physical_re h)).2]⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
