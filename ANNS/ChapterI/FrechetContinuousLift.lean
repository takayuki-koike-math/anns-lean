module

public import ANNS.ChapterI.FrechetClosedGraph

/-! # Continuous lifts detected in a Hausdorff space

A linear lift into a Fréchet space is continuous when its composition with
a continuous injective map is continuous. This closed-graph consequence
transfers L² Green operators to the native smooth-section topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.FrechetClosedGraph

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [CompleteSpace F]
    [FirstCountableTopology F]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [T2Space H]

theorem continuous_of_injective_comp (g : E →ₗ[ℝ] F) (j : F →L[ℝ] H)
    (hj : Injective j) (h : Continuous (j ∘ g)) : Continuous g := by
  apply continuous_of_graph_closed g
  have hc : IsClosed {z : E × F | j z.2=(j ∘ g) z.1} :=
    isClosed_eq (j.continuous.comp continuous_snd) (h.comp continuous_fst)
  convert hc using 1
  ext z
  change z.2=g z.1 ↔ j z.2=j (g z.1)
  exact hj.eq_iff.symm

end ANNS.FrechetClosedGraph

namespace ANNS.LinearLift

variable {𝕜 E F H : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup H] [Module 𝕜 H]

def lift (j : F →ₗ[𝕜] H) (hj : Injective j) (T : E →ₗ[𝕜] H)
    (hT : ∀ x,T x ∈ j.range) : E →ₗ[𝕜] F :=
  (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp (T.codRestrict j.range hT)

theorem lift_spec (j : F →ₗ[𝕜] H) (hj : Injective j) (T : E →ₗ[𝕜] H)
    (hT : ∀ x,T x ∈ j.range) (x : E) : j (lift j hj T hT x)=T x := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨T x,hT x⟩)

end ANNS.LinearLift
