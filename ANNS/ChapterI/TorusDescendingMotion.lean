module

public import ANNS.ChapterI.TorusCellPartition

/-! # I.8.11. Simultaneous motion on all regular sublevels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight

open Real CircleHeight
open scoped unitInterval ContDiff

/-- Small vertical motion on the unit circle, stationary precisely at the poles. -/
def slide (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * √((1-a*x.2)^2 - a^2), x.2 + a*x.1^2)

theorem slide_mem (x : circle) {a : ℝ} (ha : |a| ≤ 1/4) : slide a x.val ∈ circle := by
  have h := bounds x.property
  have h1 : |a*x.val.2| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul ha (abs_le.mpr h) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : 0 ≤ (1-a*x.val.2)^2-a^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp ha
    obtain ⟨_,hh⟩ := abs_le.mp h1
    nlinarith
  have he : x.val.1^2 + x.val.2^2 = 1 := x.property
  change (x.val.1 * √((1-a*x.val.2)^2-a^2))^2 + (x.val.2+a*x.val.1^2)^2 = 1
  rw [mul_pow,sq_sqrt h2]
  linear_combination (1 + a^2*x.val.1^2) * he

theorem slide_zero (x : ℝ × ℝ) : slide 0 x = x := by simp [slide]

theorem continuous_slide : Continuous fun p : ℝ × (ℝ × ℝ) ↦ slide p.1 p.2 := by
  unfold slide; fun_prop

def chartProduct : circle × circle ≃ₜ torus :=
  (turnHomeo.prodCongr turnHomeo).trans torusHomeomorph

theorem chart_height (p : circle × circle) :
    (chartProduct p).val.1 = (2+p.2.val.2)*p.1.val.2 := rfl

/-- Move downwards in longitude, and in the latitude direction determined by the longitude. -/
def slidePair (p : I × (circle × circle)) : circle × circle :=
  (⟨slide (-p.1.val/4) p.2.1.val, slide_mem p.2.1 (by
    rw [abs_le]; constructor <;> linarith [p.1.property.1,p.1.property.2])⟩,
   ⟨slide (-p.1.val*p.2.1.val.2/4) p.2.2.val, slide_mem p.2.2 (by
    obtain ⟨hl,hu⟩ := bounds p.2.1.property
    rw [abs_le]; constructor <;> nlinarith [p.1.property.1,p.1.property.2])⟩)

theorem slidePair_zero (x : circle × circle) : slidePair (0,x) = x := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [slidePair, slide_zero]

theorem continuous_slidePair : Continuous slidePair := by
  unfold slidePair slide
  fun_prop

end ANNS.TorusHeight
