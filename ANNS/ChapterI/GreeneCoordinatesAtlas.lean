module

public import ANNS.ChapterI.GreeneHarmonicGerm

/-! # Harmonic coordinates in the maximal atlas
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


/-- Every point has a smooth chart whose coordinate functions are harmonic
for the given metric. Neither connectedness nor noncompactness is needed. -/
theorem harmonic_coordinates (a : M) :
    ∃ e : OpenPartialHomeomorph M (Chart n),a ∈ e.source ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,Chart n) ∞ M ∧
      ∀ i : Fin n,Harmonic n e.source (fun p ↦ e p i) := by
  obtain ⟨e,hy,hs,hf,hg,_,hz⟩ :=
    harmonic_chart ((chartAt (Chart n) a).map_source (mem_chart_source _ a))
  let d := (chartAt (Chart n) a).trans e
  refine ⟨d,⟨mem_chart_source _ a,hy⟩,?_,fun i ↦ ?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact hf.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left)
        (fun _ h ↦ h.2)
    · exact contMDiffOn_chart_symm.comp (hg.contMDiffOn.mono inter_subset_left)
        (fun _ h ↦ h.2)
  · have hd : d.source = (chartAt (Chart n) a).symm '' e.source := by
      ext p
      constructor
      · intro hp
        exact ⟨chartAt (Chart n) a p,hp.2,(chartAt (Chart n) a).left_inv hp.1⟩
      · rintro ⟨y,ht,rfl⟩
        exact ⟨(chartAt (Chart n) a).map_target (hs ht),show chartAt (Chart n) a ((chartAt (Chart n) a).symm y) ∈ e.source by
          rwa [(chartAt (Chart n) a).right_inv (hs ht)]⟩
    obtain ⟨hu,h0⟩ := (solves_iff e.open_source hs).mp (hz i)
    rw [hd]
    apply of_chart e.open_source hs hu h0
    intro z ht
    change e (chartAt (Chart n) a ((chartAt (Chart n) a).symm z)) i = e z i
    rw [(chartAt (Chart n) a).right_inv (hs ht)]

end Beltrami

end ANNS.GreeneWu
