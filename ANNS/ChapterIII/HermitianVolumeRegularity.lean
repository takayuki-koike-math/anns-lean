module

public import ANNS.ChapterIII.GlobalHermitianVolume

/-! # ANNS III.2.105. Local finiteness and positivity on nonempty open sets -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem dV_image (hc : A.Admits ⟨m,c⟩) {s : Set (H m)} (hs : MeasurableSet s)
    (he : s ⊆ c.target) :
    dV g (c.symm '' s) = ∫⁻ z in s, ENNReal.ofReal (factor g c z) ∂MeasureTheory.volume := by
  have hm : MeasurableSet (c.symm '' s) := by
    rw [c.symm.image_eq_target_inter_inv_preimage he]
    have ht : MeasurableSet ((c.source.domRestrict c) ⁻¹' s) :=
      (continuousOn_iff_continuous_domRestrict.mp c.continuousOn).measurable hs
    have h := (MeasurableEmbedding.subtypeVal c.open_source.measurableSet).measurableSet_image' ht
    convert h using 1
    ext y
    refine ⟨fun h ↦ ⟨⟨y,h.1⟩,h.2,rfl⟩,?_⟩
    rintro ⟨z,h,rfl⟩
    exact ⟨z.property,h⟩
  have hi : c.symm '' s ⊆ c.source := (c.mapsTo_symm.mono_left he).image_subset
  have hf : c '' (c.symm '' s) = s := by
    rw [image_image]
    exact (Set.image_congr (g := id) fun z hz ↦ c.right_inv (he hz)).trans (image_id _)
  rw [dV_spec g hc hm hi,patch_set _ _ hm hi,hf]

instance locallyFinite : IsLocallyFiniteMeasure (dV g) := by
  constructor
  intro y
  let e := b.coord y
  have hy := e.map_source (b.mem y)
  obtain ⟨K,hK,hk,he⟩ := exists_compact_subset e.open_target hy
  have hn := e.symm.image_mem_nhds hy (mem_interior_iff_mem_nhds.mp hk)
  rw [e.left_inv (b.mem y)] at hn
  refine ⟨_,hn,?_⟩
  rw [dV_image g (b.admitted y) hK.measurableSet he]
  exact ((factor_smooth g (b.admitted y)).continuousOn.mono he).integrableOn_compact hK
    |>.lintegral_lt_top

omit [SigmaCompactSpace X] in
theorem patch_pos (hc : A.Admits ⟨m,c⟩) (hs : IsOpen S) (he : S ⊆ c.source)
    (hn : S.Nonempty) : patch g c S ≠ 0 := by
  rw [patch_set _ _ hs.measurableSet he]
  let s := c '' S
  have ho := c.isOpen_image_of_subset_source hs he
  have hi : s ⊆ c.target := (c.mapsTo.mono_left he).image_subset
  have hm := ((factor_smooth g hc).continuousOn.mono hi).aemeasurable
    (μ := MeasureTheory.volume) ho.measurableSet
  intro h
  have hz := (lintegral_eq_zero_iff' hm.ennreal_ofReal).mp h
  have ht : ∀ᵐ z ∂(MeasureTheory.volume.restrict s), False := by
    filter_upwards [hz,ae_restrict_mem ho.measurableSet] with z h₁ h₂
    exact (ENNReal.ofReal_pos.mpr (factor_pos g hc (hi h₂))).ne' h₁
  rw [ae_iff] at ht
  simp only [not_false_eq_true,ofPred_true,Measure.restrict_apply_univ] at ht
  exact (ho.measure_pos MeasureTheory.volume (hn.image _)).ne' ht

instance openPos : (dV g).IsOpenPosMeasure := by
  constructor
  rintro S hs ⟨y,hy⟩
  have ho := hs.inter (b.coord y).open_source
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left (t := (b.coord y).source)))
  rw [dV_spec g (b.admitted y) ho.measurableSet inter_subset_right]
  exact pos_of_ne_zero (patch_pos g (b.admitted y) ho inter_subset_right ⟨y,hy,b.mem y⟩)

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
