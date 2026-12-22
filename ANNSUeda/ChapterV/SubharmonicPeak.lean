module

public import ANNSUeda.ChapterV.MildestCriterion
public import ANNS.ChapterIII.SubharmonicLaplacian
public import ANNS.ChapterI.SubmeanL1

/-! # ANNS V.4.3. Equality in the area submean for a real subharmonic function. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic
open Metric MeasureTheory
open scoped Laplacian
namespace Disc
variable {D : Set ℂ} {f g : ℂ → ℝ} {z : ℂ}

theorem local_peak (hf : SubharmonicOn (Plane.ofReal f) D) (ho : IsOpen D) :
    LocalPeaks D f := by
  intro x hx hm
  obtain ⟨r,hr,hs⟩ := (small_discs (inter_mem (ho.mem_nhds hx)
    (show {y | f y ≤ f x} ∈ 𝓝 x from hm))).exists
  have hh := ball_subset_closedBall.trans hs
  obtain ⟨_,hi,hb⟩ := hf.finite_disk (hs.trans inter_subset_left) (WithBot.coe_ne_bot (a := f x))
  have he : ANNS.OneVariable.realPart (Plane.ofReal f) = f := by
    ext y
    simp [ANNS.OneVariable.realPart,Plane.ofReal]
  rw [he] at hi hb
  have hc : IntegrableOn (fun _ => f x) (ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hle : f ≤ᵐ[volume.restrict (ball x r)] (fun _ => f x) :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hy => (hh hy).2
  have hge : (∫ _ in ball x r,f x) ≤ ∫ y in ball x r,f y := by
    rwa [setIntegral_const,smul_eq_mul]
  have eq := (integral_eq_iff_of_ae_le hi hc hle).mp
    (le_antisymm (integral_mono_ae hi hc hle) hge)
  filter_upwards [ball_mem_nhds x hr] with y hy
  refine le_antisymm (hh hy).2 (le_of_not_gt ?_)
  intro hlt
  have hu := Plane.upper_iff.mp hf.upper y (hh hy).1 (f x) hlt
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds (hh hy).1)] at hu
  have hne : volume ({v | f v < f x} ∩ ball x r) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds volume (inter_mem hu (isOpen_ball.mem_nhds hy))).ne'
  obtain ⟨w,hw,heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) eq)
  exact (show f w < f x from hw.1).ne heq

end Disc

end
end ANNS.ChapterV
