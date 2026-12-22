module

public import ANNS.ChapterIII.JensenUpper

/-! # ANNS III.2.85. The clipped submean inequality followed by Jensen and a decreasing limit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Jensen

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f : E → WithBot ℝ} {a v : E} {r : ℝ}
  {ι : Type} [Fintype ι] {χ : (ι → ℝ) → ℝ} {F : ι → E → WithBot ℝ}

theorem trunc_mean (hf : ∀ i,Psh U (F i)) (hc : ConvexOn ℝ univ χ) (hm : Monotone χ)
    (hv : v ≠ 0) (hr : 0 < r) (hs : MapsTo (line a v) (closedBall 0 r) U) (b : ℝ) :
    trunc χ F b a ≤ circleAverage (trunc χ F b ∘ line a v) 0 r := by
  let G (z : ℂ) (i : ι) := clip b (F i ∘ line a v) z
  have hK : sphere 0 r ⊆ line a v ⁻¹' U := sphere_subset_closedBall.trans hs
  refine le_trans (b := χ (fun i ↦ circleAverage (fun z ↦ G z i) 0 r)) (hm ?_) ?_
  · intro i
    have h := ((hf i).slice a v hv).circle hr hs b
    have he : clip b (F i ∘ line a v) 0 = cut b (F i) a := by
      simp [cut,clip,line_zero]
    rw [he] at h
    exact h
  apply circle (G := G) hc (fun i ↦ clip_integrable ((hf i).slice a v hv).upper hr.le hK b)
  exact integrable_circle ((trunc_upper hf hc hm b).comp (line_cont a v).continuousOn
    (fun _ h ↦ h)) (fun _ ↦ floor hm F b _) hr hK

theorem trunc_psh (ho : IsOpen U) (hf : ∀ i,Psh U (F i))
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) (b : ℝ) :
    Psh U (Plane.ofReal (trunc χ F b)) := by
  have hu := trunc_upper hf hc hm b
  refine (disk_iff ho).mpr ⟨Plane.upper_iff.mpr hu,?_⟩
  intro a v hv r hr hs c
  have hK : sphere 0 r ⊆ line a v ⁻¹' U := sphere_subset_closedBall.trans hs
  have h : UpperSemicontinuousOn (trunc χ F b ∘ line a v) (line a v ⁻¹' U) := hu.comp (line_cont a v).continuousOn (fun _ e ↦ e)
  exact WithBot.coe_le_coe.mpr ((trunc_mean hf hc hm hv hr hs b).trans
    (circleAverage_mono (integrable_circle h (fun _ ↦ floor hm F b _) hr hK)
      (clip_integrable (Plane.upper_iff.mpr h) hr.le hK c)
      (fun z _ ↦ WithBot.coe_le_coe.mp (le_clip c (Plane.ofReal (trunc χ F b) ∘ line a v) z))))

def compose (χ : (ι → ℝ) → ℝ) (F : ι → E → WithBot ℝ) (y : E) : WithBot ℝ :=
  ⨅ j : ℕ, Plane.ofReal (trunc χ F (-j)) y

theorem extended (ho : IsOpen U) (hf : ∀ i,Psh U (F i))
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) : Psh U (compose χ F) := by
  apply decreasing (F := fun j : ℕ ↦ Plane.ofReal (trunc χ F (-j))) ho
    (fun _ ↦ trunc_psh ho hf hc hm _)
  intro y _ j k hjk
  refine WithBot.coe_le_coe.mpr (hm (fun i ↦ cut_le.mpr ⟨?_,(cut_order _ _ _).2⟩))
  exact le_trans (neg_le_neg (Nat.cast_le.mpr hjk)) (cut_order _ _ _).1

end ANNS.ChapterIII.Plurisubharmonic.Jensen
