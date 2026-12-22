module

public import ANNSUedaBridge.HermanGermReturn

/-! # ANNS III.3.11. Subtract the unit translation from the endpoint germ. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
theorem EndpointPath.error (h : EndpointPath T b₁) (s : SmoothPair T) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ HasDerivAt g 0 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), b₁ (x+1+g x) = (T:CircleDeg1Lift) (b₁ x) := by
  obtain ⟨v,a,b,c,k⟩ := h.transition s
  refine ⟨fun x => v x-(x+1),a.sub (analyticAt_id.add analyticAt_const),by simp [b],?_,?_⟩
  · have e := c.sub ((hasDerivAt_id' (0:ℝ)).add_const 1)
    rw [sub_self] at e
    exact e
  filter_upwards [k] with x i
  rw [add_comm (x+1),sub_add_cancel,i]

theorem EndpointPath.fundamental (h : EndpointPath T b₁) (s : SmoothPair T) :
    ∃ k, Fundamental T (b₁ ∘ k) := by
  obtain ⟨v,a,b,c,t⟩ := h.error s
  obtain ⟨R,l,f⟩ := Metric.eventually_nhds_iff_ball.mp t
  obtain ⟨r,d,g⟩ := h.margin
  obtain ⟨k,u,q,j⟩ := flat_chart a b c (lt_min_iff.mpr ⟨l,d⟩)
  refine ⟨k,fun x i => (h.reg _).comp (q x i).1,?_,?_⟩
  · intro x i
    rw [deriv_comp x (h.reg _).differentiableAt (q x i).1.differentiableAt]
    exact mul_pos (g x i _ (lt_min_iff.mp (u x)).2) (q x i).2
  have e : k 0 ∈ ball 0 R := by
    rw [mem_ball,Real.dist_eq]
    exact (lt_min_iff.mp (u 0)).1
  have w := (q 0 ⟨le_rfl,zero_le_one⟩).1.continuousAt
  filter_upwards [j,w (isOpen_ball.mem_nhds e)] with x i n
  rw [comp_apply,comp_apply,i,f _ n]
end Herman
end
end ANNS.ChapterIII.Dynamics
