module

public import ANNS.ChapterI.ChartCurrentCohomology
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Full smooth charts constructed from actual diffeomorphisms

A diffeomorphism onto a nonempty Euclidean open set supplies the full chart
and its maximal-atlas proof. Thus callers of the native chart/current API
need not provide atlas compatibility as a separate mathematical premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.DiffeomorphismChart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (U : Opens E) (hU : Nonempty U) (f : M ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ U)

def chart : OpenPartialHomeomorph M E :=
  f.toHomeomorph.toOpenPartialHomeomorph.trans (U.openPartialHomeomorphSubtypeCoe hU)

theorem chart_source : (chart U hU f).source=univ := by
  simp [chart]

theorem chart_target : (chart U hU f).target=U := by
  simp [chart]

theorem chart_apply (x : M) : chart U hU f x=(f x : E) := rfl

theorem chart_symm_apply (y : U) : (chart U hU f).symm y=f.symm y := by
  change f.symm ((U.openPartialHomeomorphSubtypeCoe hU).symm y)=f.symm y
  exact congrArg f.symm ((U.openPartialHomeomorphSubtypeCoe hU).left_inv (mem_univ y))

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chart_mem_maximalAtlas : chart U hU f ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiff_subtypeVal.comp f.contMDiff).contMDiffOn
  · intro x hx
    have hxU : x ∈ U := by rw [chart_target U hU f] at hx; exact hx
    have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
        (fun y : U ↦ (chart U hU f).symm y) ⟨x,hxU⟩ := by
      have he : (fun y : U ↦ (chart U hU f).symm y)=f.symm := funext (chart_symm_apply U hU f)
      rw [he]
      exact f.symm.contMDiff.contMDiffAt
    exact (contMDiffAt_subtype_iff.mp hs).contMDiffWithinAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem targetOpen_eq : ChartScalarReconstruction.targetOpen (chart U hU f)=U :=
  SetLike.coe_injective (chart_target U hU f)

end ANNS.DiffeomorphismChart
