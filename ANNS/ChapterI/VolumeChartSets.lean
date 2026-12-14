module

public import ANNS.ChapterI.EllipticPartitionMeasure
public import ANNS.ChapterI.RiemannianChartJacobian

/-! # Coordinate images of measurable sets on overlaps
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

namespace ANNS.RiemannianDensity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {s : Set M} {c d : OpenPartialHomeomorph M (Fin n → ℝ)}

def inChart (c : OpenPartialHomeomorph M (Fin n → ℝ)) (s : Set M) :=
  c.symm ⁻¹' s ∩ c.target

theorem inChart_measurable (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hs : MeasurableSet s) : MeasurableSet (inChart c s) := by
  have hm := (continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm).measurable
  have hh := (MeasurableEmbedding.subtypeVal c.open_target.measurableSet).measurableSet_image'
    (hm hs)
  change MeasurableSet ((Subtype.val : c.target → (Fin n → ℝ)) ''
    ((Subtype.val : c.target → (Fin n → ℝ)) ⁻¹' (c.symm ⁻¹' s))) at hh
  rwa [image_preimage_eq_inter_range,Subtype.range_val] at hh

omit [MeasurableSpace M] [BorelSpace M] in
theorem overlap_inChart (hs : s ⊆ c.source) :
    (c.symm.trans d) '' (inChart c s ∩ (c.symm.trans d).source) = inChart d s := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,ht⟩,rfl⟩
    refine ⟨?_,((c.symm.trans d).mapsTo ht).1⟩
    change d.symm (d (c.symm z)) ∈ s
    rw [d.left_inv (show c.symm z ∈ d.source from ht.2)]
    exact hz.1
  rintro ⟨hy,hyt⟩
  have ht : y ∈ (c.symm.trans d).target := ⟨hyt,hs hy⟩
  refine ⟨_,⟨⟨?_,((c.symm.trans d).map_target ht).1⟩,(c.symm.trans d).map_target ht⟩,
    (c.symm.trans d).right_inv ht⟩
  change c.symm (c (d.symm y)) ∈ s
  rw [c.left_inv (hs hy)]
  exact hy

theorem restrict_lintegral (f : (Fin n → ℝ) → ℝ) {A K : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hK : MeasurableSet K) (hz : ∀ x ∈ A,x ∉ K → f x = 0) :
    (∫⁻ x in A ∩ K,ENNReal.ofReal (f x)) = ∫⁻ x in A,ENNReal.ofReal (f x) := by
  rw [inter_comm,← Measure.restrict_restrict hK,← lintegral_indicator hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := A) hA] with x hx
  by_cases hk : x ∈ K
  · exact indicator_of_mem hk _
  rw [indicator_of_notMem hk,hz x hx hk,ENNReal.ofReal_zero]

end ANNS.RiemannianDensity
