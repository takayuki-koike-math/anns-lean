module

public import ANNS.ChapterIII.OpenRealTest

/-! # ANNS III.2.82. A smooth majorant on each compact set and Riesz representation inside the open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory MeasureTheory.Measure Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

variable {n : ℕ} {Ω : Opens (H n)}

theorem majorant (f : C_c(Ω,ℝ)) :
    ∃ ψ : RTest Ω, (∀ x, 0 ≤ ψ x) ∧ 0 ≤ inclusion Ω ψ + f := by
  let K := tsupport f
  have hk : IsCompact K := f.hasCompactSupport
  obtain ⟨ψ,hψ,he⟩ := bump (Ω := Ω) (hk.image continuous_subtypeVal)
    (image_subset_iff.mpr (fun x _ ↦ x.prop))
  obtain ⟨c,hc⟩ := hk.bddBelow_image f.continuous.continuousOn
  refine ⟨|c| • ψ,fun x ↦ mul_nonneg (abs_nonneg _) (hψ x),?_⟩
  intro z
  change 0 ≤ |c| * ψ z + f z
  by_cases hz : z ∈ K
  · rw [he _ (mem_image_of_mem _ hz),mul_one]
    linarith [neg_le_abs c,hc (mem_image_of_mem f hz)]
  rw [image_eq_zero_of_notMem_tsupport hz,add_zero]
  exact mul_nonneg (abs_nonneg _) (hψ z)

theorem represented (L : RTest Ω →ₗ[ℝ] ℝ) (hp : ∀ ψ,(∀ x,0 ≤ ψ x) → 0 ≤ L ψ) :
    ∃ μ : Measure Ω,IsLocallyFiniteMeasure μ ∧ ∀ ψ,L ψ = ∫ z : Ω, ψ z ∂μ := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  refine representation (inclusion Ω) (inclusion_inj Ω) ?_
    L (fun ψ h ↦ hp ψ ((nonneg_inclusion ψ).mp h))
  intro f
  obtain ⟨ψ,_,h⟩ := majorant f
  exact ⟨ψ,h⟩

theorem local_map (μ : Measure Ω) [IsLocallyFiniteMeasure μ] :
    LocallyIntegrableOn (fun _ ↦ (1:ℂ)) Ω (μ.map Subtype.val) := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hs hk
  have hc : IsCompact ((Subtype.val : Ω → H n) ⁻¹' K) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · simpa using hs
  rw [integrableOn_const_iff,Measure.map_apply measurable_subtypeVal hk.measurableSet]
  exact Or.inr hc.measure_lt_top

end ANNS.ChapterIII.Plurisubharmonic.Representation
