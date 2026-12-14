module

public import ANNS.ChapterI.RelativeSmoothing
public import ANNS.ChapterI.SmoothHomotopy

/-! # I.8.12. Relative smoothing of a homotopy, ANNS I.8.13. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

/-- For any two homotopic smooth maps, the full real cylinder admits a
smooth homotopy with the exact prescribed endpoint maps. -/
theorem smooth_homotopy {f g : C(M,N)} (hf : ContMDiff J L ∞ f) (hg : ContMDiff J L ∞ g)
    (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → N,ContMDiff (𝓘(ℝ,ℝ).prod J) L ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) ∧
      ∃ hK : Continuous K, Nonempty (ContinuousMap.HomotopyRel (show C(ℝ × M,N) from by let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M; exact H.extend.uncurry) ⟨K,hK⟩
        {z : ℝ × M | z.1=0 ∨ z.1=1}) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  let : IsManifold 𝓘(ℝ,ℝ × E) ∞ (ℝ × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ M
  let h : C(ℝ × M,N) := H.extend.uncurry
  let S : Set (ℝ × M) := {z | z.1=0 ∨ z.1=1}
  have hS : IsClosed S :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)
  have hl : Extends (ℝ × E) F h S := by
    intro z hz
    rcases hz with hz | hz
    · have hn : z.1 ≠ 1 := hz ▸ zero_ne_one
      refine ⟨_,continuous_fst.continuousAt.preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hn),f ∘ Prod.snd,by rw [modelWithCornersSelf_prod];exact (hf.comp contMDiff_snd).contMDiffOn,?_⟩
      intro w hw
      have h0 : w.1=0 := hw.2.resolve_right hw.1
      change f w.2=H.extend w.1 w.2
      rw [h0,H.extend_zero]
    have hn : z.1 ≠ 0 := hz ▸ one_ne_zero
    refine ⟨_,continuous_fst.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds hn),g ∘ Prod.snd,by rw [modelWithCornersSelf_prod];exact (hg.comp contMDiff_snd).contMDiffOn,?_⟩
    intro w hw
    have h1 : w.1=1 := hw.2.resolve_left hw.1
    change g w.2=H.extend w.1 w.2
    rw [h1,H.extend_one]
  obtain ⟨K,hK,he,hD⟩ := relative h.continuous hS hl
  refine ⟨K,?_,?_,?_,hK.continuous,hD⟩
  · rwa [modelWithCornersSelf_prod] at hK
  · intro x
    have e := he (x:=(0,x)) (Or.inl rfl)
    change K (0,x)=H.extend 0 x at e
    rwa [H.extend_zero] at e
  intro x
  have e := he (x:=(1,x)) (Or.inr rfl)
  change K (1,x)=H.extend 1 x at e
  rwa [H.extend_one] at e

end ANNS.RelativeSmoothing
