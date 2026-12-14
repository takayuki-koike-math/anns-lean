module

public import ANNS.ChapterI.TorusCellSection
public import ANNS.ChapterI.TorusSmoothConvolution

/-! # Haar measure is the Euclidean volume in injective fundamental-cell regions

Restriction of the proved fundamental-cell measure-preserving quotient
gives the local volume formula. This is a property of the same Haar
measure used in all torus L2 estimates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem quotient_injOn_cell {n : ℕ} (a : Fin n → ℝ) : InjOn (quotientMap n) (cell a) := by
  intro x hx y hy h
  rw [← cellSection_quotient hx,← cellSection_quotient hy,h]

theorem quotient_region_measurePreserving {n : ℕ} {a : Fin n → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (ha : U ⊆ cell a) :
    MeasurePreserving (quotientMap n) (volume.restrict U) ((haar n).restrict (quotientMap n '' U)) := by
  have hi := (quotient_isOpenMap n U hU).measurableSet
  have hmp := (quotient_cell_measurePreserving a).restrict_preimage hi
  have he : quotientMap n ⁻¹' (quotientMap n '' U) ∩ cell a=U := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      have hxy := quotient_injOn_cell a (ha hy) hx he
      simpa only [← hxy] using hy
    · intro hx
      exact ⟨mem_image_of_mem _ hx,ha hx⟩
  simpa only [Measure.restrict_restrict ((quotientMap_continuous n).measurable hi),he] using hmp

theorem quotient_region_integral {n : ℕ} {a : Fin n → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (ha : U ⊆ cell a) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Torus n → F) (hf : AEStronglyMeasurable f ((haar n).restrict (quotientMap n '' U))) :
    (∫ y in U,f (quotientMap n y))=∫ x in quotientMap n '' U,f x ∂haar n := by
  have hmp := quotient_region_measurePreserving hU ha
  have hf' : AEStronglyMeasurable f ((volume.restrict U).map (quotientMap n)) := by
    rwa [hmp.map_eq]
  simpa only [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hf').symm

end ANNS.TorusL2
