module

public import ANNSUedaBridge.HermanEdgeResponse

/-! # ANNS III.3.11. Adding two solutions on the same cylinder. -/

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
theorem response_add (a : Response A M F G J) (b : Response A N U V K) :
    Response A (M+N) (F+U) (G+V) (J+K) := by
  refine ⟨fun z => (norm_add_le _ _).trans (add_le_add (a.in_bound z) (b.in_bound z)),
    fun z => ?_,fun z => ?_,a.input.add b.input,a.output.add b.output,
    fun z => ?_,fun z => ?_,?_⟩
  · rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (a.out_bound z) (b.out_bound z))
  · rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (a.bound z) (b.bound z))
  · rw [Pi.add_apply,a.period,b.period,Pi.add_apply]
  · rw [Pi.add_apply,Pi.add_apply,jac_add]
    exact (a.diff z).add (b.diff z)
  obtain ⟨x,u⟩ := a.limit
  obtain ⟨y,t⟩ := b.limit
  exact ⟨x+y,u.add t⟩

/-- Two translated sources. The bound is on their sum of norms and
does not involve the distance 2d between their nominal centres. -/
def Edges (A d M : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ P Q, Source A (M/2) P ∧ Source A (M/2) Q ∧
    F = vertical (-d) P + vertical d Q

theorem Edges.free (a : Edges A d M F) : BoundedWaves A M F := by
  obtain ⟨P,Q,p,q,rfl⟩ := a
  exact ((vertical_bounded (p.unweight envelope_le) _).add
    (vertical_bounded (q.unweight envelope_le) _)).weaken (by linarith)
end Herman
end
end ANNS.ChapterIII.Dynamics
