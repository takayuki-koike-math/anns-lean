module

public import ANNS.ChapterI.GreeneChartTests

/-! # Smooth tests in a chart with arbitrary open support constraint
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


theorem Test.pull (h : Test n U g) (hs : tsupport g ⊆ (chartAt (Chart n) a).source) :
    ContDiff ℝ ∞ (transport (chartAt (Chart n) a).symm g) ∧ HasCompactSupport (transport (chartAt (Chart n) a).symm g) ∧
      tsupport (transport (chartAt (Chart n) a).symm g) ⊆ window n a U := by
  have hb := transport_support (e := (chartAt (Chart n) a).symm) h.compact hs Subset.rfl
  obtain ⟨hc,ht⟩ := transport_compact (e := (chartAt (Chart n) a).symm) h.compact hs
  refine ⟨real_smooth_global (chartAt (Chart n) a).open_target ?_ ht,hc,fun y hy ↦ ⟨ht hy,?_⟩⟩
  · exact (chart_smooth_on h.smooth a).congr fun _ hz ↦ transport_apply (e := (chartAt (Chart n) a).symm) hz
  · obtain ⟨p,hp,rfl⟩ := hb hy
    change (chartAt (Chart n) a).symm (chartAt (Chart n) a p) ∈ U
    rw [(chartAt (Chart n) a).left_inv (hs hp)]
    exact h.support hp

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] in
theorem window_chart {V : Set (Chart n)} (ho : IsOpen V) (hs : V ⊆ (chartAt (Chart n) a).target) :
    IsOpen ((chartAt (Chart n) a).symm '' V) ∧ (chartAt (Chart n) a).symm '' V ⊆ (chartAt (Chart n) a).source := by
  refine ⟨?_,image_subset_iff.mpr (fun _ hy ↦ (chartAt (Chart n) a).map_target (hs hy))⟩
  rw [(chartAt (Chart n) a).symm.image_eq_target_inter_inv_preimage hs]
  exact (chartAt (Chart n) a).isOpen_inter_preimage ho

theorem from_chart {V : Set (Chart n)} (hs : V ⊆ (chartAt (Chart n) a).target)
    (hf : ContDiffOn ℝ ∞ (f ∘ (chartAt (Chart n) a).symm) V) :
    ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f ((chartAt (Chart n) a).symm '' V) := by
  have ht : (chartAt (Chart n) a).symm '' V ⊆ (chartAt (Chart n) a).source :=
    image_subset_iff.mpr (fun _ hy ↦ (chartAt (Chart n) a).map_target (hs hy))
  apply ((contMDiffOn_iff_contDiffOn.mpr hf).comp
    ((contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas a)).mono ht)
    (fun p hp ↦ ?_)).congr
  · intro p hp
    simp only [comp_apply,(chartAt (Chart n) a).left_inv (ht hp)]
  · obtain ⟨y,hy,rfl⟩ := hp
    rw [mem_preimage,(chartAt (Chart n) a).right_inv (hs hy)]
    exact hy

theorem push [T2Space M] {G : Chart n → ℝ}
    (hg : ContDiffOn ℝ ∞ G (chartAt (Chart n) a).target)
    (hc : HasCompactSupport G) (hs : tsupport G ⊆ window n a U) :
    Test n U (transport (chartAt (Chart n) a) G) := by
  have hs' := hs.trans inter_subset_left
  obtain ⟨ht,hb⟩ := transport_compact (e := chartAt (Chart n) a) hc hs'
  refine ⟨smooth_of_support (chartAt (Chart n) a).open_source ?_ hb,ht,?_⟩
  · exact ((contMDiffOn_iff_contDiffOn.mpr hg).comp
      (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas a)) (chartAt (Chart n) a).mapsTo).congr
      (fun _ hp ↦ transport_apply hp)
  · exact (transport_support (e := chartAt (Chart n) a) hc hs' Subset.rfl).trans
      (image_subset_iff.mpr (fun _ hy ↦ (hs hy).2))


end Beltrami

end ANNS.GreeneWu
