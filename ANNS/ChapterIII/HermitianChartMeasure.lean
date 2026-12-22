module

public import ANNS.ChapterIII.BundleVolumeQuotient

/-! # ANNS III.2.105. The positive volume in each chart and its Borel pushforward -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

/-- Factor (140) relative to the Lebesgue measure of ℂⁿ. -/
def factor (c : OpenPartialHomeomorph X (H m)) (z : H m) : ℝ :=
  2 ^ m * (baseEntries g c z).det.re

theorem factor_pos (hc : A.Admits ⟨m,c⟩) {z : H m} (hz : z ∈ c.target) :
    0 < factor g c z :=
  mul_pos (by positivity) (Complex.pos_iff.mp (baseEntries_valid g hc hz).1.det_pos).1

theorem factor_smooth (hc : A.Admits ⟨m,c⟩) :
    ContDiffOn ℝ ∞ (factor g c) c.target := by
  intro z hz
  have h : FiberHodge.SmoothAt (baseEntries g c) z := (baseEntries_valid g hc hz).2
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z h.det)).contDiffWithinAt

def weighted (c : OpenPartialHomeomorph X (H m)) : Measure (H m) :=
  MeasureTheory.volume.withDensity (fun z ↦ ENNReal.ofReal (factor g c z))

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_image (c : OpenPartialHomeomorph X (H m)) (hs : MeasurableSet S)
    (he : S ⊆ c.source) : MeasurableSet (c '' S) := by
  rw [c.image_eq_target_inter_inv_preimage he]
  have ht : MeasurableSet ((c.target.domRestrict c.symm) ⁻¹' S) :=
    (continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm).measurable hs
  have hm := (MeasurableEmbedding.subtypeVal c.open_target.measurableSet).measurableSet_image' ht
  convert hm using 1
  ext y
  refine ⟨fun h ↦ ⟨⟨y,h.1⟩,h.2,rfl⟩,?_⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨z.property,h⟩

def patch (c : OpenPartialHomeomorph X (H m)) : Measure X :=
  ((weighted g c).restrict c.target).map c.symm

theorem patch_apply (c : OpenPartialHomeomorph X (H m)) (hs : MeasurableSet S) :
    patch g c S = weighted g c (c '' (S ∩ c.source)) := by
  rw [patch,Measure.map_apply_of_aemeasurable
    (c.continuousOn_symm.aemeasurable c.open_target.measurableSet) hs,
    Measure.restrict_apply' c.open_target.measurableSet,c.image_eq_target_inter_inv_preimage
      (inter_subset_right : S ∩ c.source ⊆ c.source)]
  congr 1
  ext y
  exact ⟨fun hy ↦ ⟨hy.2,hy.1,c.map_target hy.2⟩,fun hy ↦ ⟨hy.2.1,hy.1⟩⟩

theorem patch_set (c : OpenPartialHomeomorph X (H m)) (hs : MeasurableSet S)
    (he : S ⊆ c.source) :
    patch g c S = ∫⁻ z in c '' S, ENNReal.ofReal (factor g c z) ∂MeasureTheory.volume := by
  rw [patch_apply g c hs,inter_eq_self_of_subset_left he,weighted,withDensity_apply _
    (measurable_image c hs he)]

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
