module

public import ANNS.ChapterI.ChartScalarReconstruction
public import ANNS.ChapterIII.IntegrationCharacterization
public import ANNS.ChapterIII.IntegrationMeasures
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # ANNS III.2.103. Banach–Steinhaus on a fixed-support Fréchet space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.WeakLimit

open SmoothBundle SmoothBundle.CoordinateCover

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)


variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem stage (K : Set M) (G : ι → C.supported K →L[ℂ] ℂ) (g : C.supported K → ℂ)
    (he : ∀ f,Tendsto (fun i ↦ G i f) l (𝓝 (g f))) : Continuous g := by
  have ht : Tendsto (fun i f ↦ G i f) l (𝓝 g) := tendsto_pi_nhds.mpr he
  let : CompleteSpace (C.supported K) := C.supported_complete K
  let : (uniformity (C.supported K)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : BaireSpace (C.supported K) := inferInstance
  exact (continuousLinearMapOfTendsto G ht).continuous

end ANNS.ChapterIII.WeakLimit
