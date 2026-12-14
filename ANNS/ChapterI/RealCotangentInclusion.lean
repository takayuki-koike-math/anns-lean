module

public import ANNS.ChapterI.CotangentSmoothCoordinates

/-! # Real covectors inside the complex-valued native cotangent bundle

The inclusion is postcomposition with the ordinary real-to-complex linear
map and is smooth for the native bundle atlases.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CotangentCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

abbrev RealModel := E →L[ℝ] ℝ
abbrev RealFiber (x : M) := TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ
abbrev RealSpace := TotalSpace (RealModel (E := E)) (RealFiber (E := E) (M := M))

def complexInclusion (p : RealSpace (E := E) (M := M)) : Space (E := E) (M := M) :=
  ⟨p.proj,Complex.ofRealCLM.comp p.snd⟩

theorem complexInclusion_contMDiff :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,RealModel (E := E)))
      (𝓘(ℝ,E).prod 𝓘(ℝ,Model (E := E))) ∞ (complexInclusion (E := E) (M := M)) := by
  intro p
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨Bundle.contMDiffAt_proj _,?_⟩
  have h := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,RealModel (E := E)))
      (𝓘(ℝ,E).prod 𝓘(ℝ,RealModel (E := E))) ∞ (id : RealSpace (E := E) (M := M) → _) p)).2
  let L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM
  apply (L.contMDiff.contMDiffAt.comp p h).congr_of_eventuallyEq
  filter_upwards [] with q
  apply ContinuousLinearMap.ext
  intro v
  simp only [complexInclusion,hom_trivializationAt,Trivialization.continuousLinearMap_apply,
    Trivial.fiberBundle_trivializationAt',Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,Function.comp_apply,id_eq]
  rfl

end ANNS.CotangentCoordinates
