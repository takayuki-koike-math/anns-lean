module

public import ANNS.ChapterIII.GradientRatioDirection

/-! # ANNS III.2.57. Uniform estimates over the compact ball of normalized gradient directions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology Metric
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ComplexTangent
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z : Set E}
open Oka.Second
variable {T : E → ℂ} {W : Set E}
variable {w : Total E} {x : E}
open ANNS.ChapterIII.Gradient

/-- Only the values on the selected directions will enter the final estimate.
    Compactness is applied to inequalities, without requiring continuity of this lift. -/
def selected (F : E → ℂ) (w : Total E) : ℝ :=
  if w = lifted F w.1 ∧ F w.1 ≠ 0 then ‖F w.1‖ else 0

theorem at_lift (F : E → ℂ) (x : E) : selected F (lifted F x) = ‖F x‖ := by
  change (if lifted F x = lifted F x ∧ F x ≠ 0 then ‖F x‖ else 0) = _
  by_cases hf : F x = 0 <;> simp [hf]

theorem value_bounds (F : E → ℂ) (w : Total E) :
    0 ≤ selected F w ∧ selected F w ≤ ‖F w.1‖ := by
  unfold selected
  split_ifs <;> simp

theorem away (hw : w ∉ ratio F) :
    Estimate (𝓝 w) (selected F) (fun v => ‖fderiv ℂ F v.1‖) := by
  refine ⟨1/2,⟨by norm_num,by norm_num⟩,1,one_pos,?_⟩
  have ho : IsOpen (ratio F)ᶜ := isClosed_closure.isOpen_compl
  filter_upwards [ho.mem_nhds hw] with v hv
  have he : ¬ (v = lifted F v.1 ∧ F v.1 ≠ 0) := fun h =>
    hv (h.1.symm ▸ lifted_mem h.2)
  rw [selected,ite_eq_right he,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)]
  positivity

variable [FiniteDimensional ℂ E]

theorem over_zero (hf : AnalyticAt ℂ F w.1) (hz : F w.1 = 0) :
    Estimate (𝓝 w) (selected F) (fun v => ‖fderiv ℂ F v.1‖) := by
  by_cases hw : w ∈ ratio F
  · obtain ⟨m,hm,K,hk,h⟩ := scalar_order hf
    have ht : ‖scalar w‖ < 1/2 := by rw [scalar_zero hf hw hz,norm_zero]; norm_num
    refine ⟨exponent m,between hm,2 * K ^ (((m+1 : ℕ) : ℝ)⁻¹),by positivity,?_⟩
    filter_upwards [h,scalar_analytic.continuousAt.norm.eventually (gt_mem_nhds ht)]
      with v hv ht'
    rw [selected]
    split_ifs with he
    · have hv' := hv (he.1.symm ▸ lifted_mem he.2)
      apply power_estimate hm (norm_nonneg _) (norm_nonneg _) hk (norm_nonneg _)
        (ht'.le.trans (by norm_num : (1:ℝ)/2 ≤ 1)) hv'
      have et : scalar v = scalar (lifted F v.1) := congrArg scalar he.1
      rw [et] at ht' ⊢
      exact recover he.2 ht'.le
    rw [Real.zero_rpow (between hm).1.ne']
    positivity
  exact away hw

theorem holomorphic (hf : AnalyticAt ℂ F p) (hz : F p = 0) :
    Estimate (𝓝 p) (fun x => ‖F x‖) (fun x => ‖fderiv ℂ F x‖) := by
  let B := closedBall (0 : Pair E) 1
  have hb : IsCompact B := isCompact_closedBall _ _
  have hp : IsCompact ({p} : Set E) := isCompact_singleton
  have he : ∀ w ∈ ({p} : Set E) ×ˢ B, Estimate (𝓝 w) (selected F)
      (fun v => ‖fderiv ℂ F v.1‖) := by
    rintro ⟨x,t⟩ ⟨(rfl : x = p),_⟩
    exact over_zero hf hz
  have hu : ∀ w ∈ ({p} : Set E) ×ˢ B, ∀ᶠ v in 𝓝 w, selected F v ≤ 1 := by
    intro w hw
    have hf' : AnalyticAt ℂ F w.1 := by rw [show w.1 = p from hw.1]; exact hf
    have hv : ‖F w.1‖ < 1 := by rw [show w.1 = p from hw.1,hz,norm_zero]; exact one_pos
    filter_upwards [(hf'.comp left_analytic).continuousAt.norm.eventually
      (gt_mem_nhds hv)] with v h
    exact (value_bounds F v).2.trans h.le
  obtain ⟨θ,hθ,K,hk,U,ho,hs,hy⟩ := compact_control
    (fun w => (value_bounds F w).1) (fun _ => norm_nonneg _) (hp.prod hb) he hu
  obtain ⟨u,v,hu,_,hsu,hbv,huv⟩ := generalized_tube_lemma hp hb ho hs
  refine ⟨θ,hθ,K,hk,?_⟩
  filter_upwards [hu.mem_nhds (hsu (mem_singleton p))] with x hx
  have h := (hy (lifted F x) (huv ⟨hx,hbv (direction_ball F x)⟩)).2
  rwa [at_lift] at h

end ANNS.ChapterIII.GradientGraph

