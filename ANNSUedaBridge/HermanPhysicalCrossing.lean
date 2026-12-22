module

public import ANNSUedaBridge.HermanPhysicalSeam

/-! # ANNS III.3.11. Location of the representative before the last unit step. -/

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
theorem unit_sub_band (i : z ∈ band r) : z-1 ∈ band r := by
  simpa only [band,mem_ofPred_eq,sub_im,one_im,sub_zero] using i

theorem PeriodData.physical_crossing (a : PeriodData A d r F J)
    (i : withinUnit z) (h : z ∈ band 2) (u : F z ∈ band 2) (j : 1 ≤ (F z).re) :
    invFun J (F z-1) ∈ crossingRegion A d := by
  have t := a.end_interval i h j
  have k := abs_le.mp (a.window_horizontal (small_window t (unit_sub_band u)))
  rw [sub_re,one_re] at k
  have q := abs_le.mp (a.physical_re h)
  have v : |(invFun J (F z-1)).im| ≤ 3 := (a.window_inverse t (unit_sub_band u)).2
  exact ⟨by linarith [i.1],by linarith [i.2],Or.inl (by linarith [a.tall])⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
