module

public import ANNSUedaBridge.HermanEdgeTranslate

/-! # ANNS III.3.11. The existing cylinder solver works without changing the constants after translation. -/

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
theorem vertical_response (u : Response A M F G J) (d : ℝ) :
    Response A M (vertical d F) (vertical d G) (vertical d J) := by
  have v : Continuous (fun z : ℂ => z+d*I) := continuous_id.add continuous_const
  refine ⟨fun _ => u.in_bound _,fun _ => u.out_bound _,fun _ => u.bound _,
    u.input.comp v,u.output.comp v,vertical_period u.period _,?_,?_⟩
  · intro z
    unfold vertical
    simpa only [comp_def,id_eq,ContinuousLinearMap.comp_id] using!
      (u.diff (z+d*I)).comp z ((hasFDerivAt_id (𝕜:=ℝ) z).add_const (d*I))
  obtain ⟨c,t⟩ := u.limit
  exact ⟨c,t.comp (vertical_top _)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
