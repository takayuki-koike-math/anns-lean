module

public import ANNS.ChapterIII.SerrePolarSpace

/-! # ANNS III.2.132. Banach spaces of linear functionals and change of seminorm. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

variable {p q : Seminorm ℂ E}

def gaugeStep (h : p ≤ q) : Gauged q →L[ℂ] Gauged p :=
  ((gaugeId q).symm.trans (gaugeId p)).toLinearMap.mkContinuous 1 (by
    intro x
    rw [one_mul]
    exact h (show E from x))

def polarStep (h : p ≤ q) : Polar p →L[ℂ] Polar q :=
  ContinuousLinearMap.precomp ℂ (gaugeStep h)

theorem polarStep_apply (h : p ≤ q) (f : Polar p) (x : E) :
    polarStep h f (gaugeId q x) = f (gaugeId p x) := rfl

theorem polarStep_le (h : p ≤ q) (f : Polar p) : ‖polarStep h f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  obtain ⟨x,rfl⟩ := (gaugeId q).surjective y
  rw [polarStep_apply,gaugeId_norm]
  exact (norm_control _ _ x).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg f))

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem polarStep_map (h : p ≤ q) (a : Continuous p) (b : Continuous q) (f : Polar p) :
    polarMap q b (polarStep h f) = polarMap p a f := rfl

variable [PolynormableSpace ℂ E]
open scoped NNReal

omit [IsTopologicalAddGroup E] in
theorem unit_in_nhds {V : Set E} (v : V ∈ 𝓝 0) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ x, q x ≤ 1 → x ∈ V := by
  obtain ⟨r,a,t⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp v
  refine ⟨(2:ℝ≥0) • r,a.const_smul (2:ℝ≥0),fun x hx => t (r.mem_ball_zero.mpr ?_)⟩
  rw [smul_apply,NNReal.smul_def] at hx
  norm_num at hx
  linarith

end ANNS.ChapterIII.SupportDuality

