module

public import ANNS.ChapterIII.ComplexBundles

/-! # ANNS III.2.3(iv). Hausdorff and second-countable total spaces -/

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

open Bundle Atlas

namespace BundleAtlas

variable {ι : Type} {proj : Z → X} (A : Atlas X) (B : Atlas Y)
    (t : ι → Trivialization Y proj) (c : ∀ p, ∃ i, p ∈ (t i).baseSet)

include c in
theorem countable_total [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology Z := by
  obtain ⟨r,hr,h⟩ := isOpen_iUnion_countable (fun i ↦ (t i).baseSet) fun i ↦ (t i).open_baseSet
  let := hr.to_subtype
  let U (i : r) := (t i.val).source
  have : ∀ i, SecondCountableTopology (U i) := fun i ↦
    (t i.val).toOpenPartialHomeomorph.toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U) (fun i ↦ (t i.val).open_source)
  apply eq_univ_of_forall
  intro z
  have hz : proj z ∈ ⋃ i ∈ r, (t i).baseSet := by
    rw [h]
    exact mem_iUnion.mpr (c (proj z))
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,(t i).mem_source.mpr hz⟩

include c in
theorem separated_total [T2Space X] [T2Space Y] (hc : Continuous proj) : T2Space Z := by
  constructor
  intro x y hxy
  by_cases hb : proj x = proj y
  · obtain ⟨i,hi⟩ := c (proj x)
    let e := (t i).toOpenPartialHomeomorph
    have hx : x ∈ e.source := (t i).mem_source.mpr hi
    have hy : y ∈ e.source := (t i).mem_source.mpr (hb ▸ hi)
    obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation (fun h ↦ hxy (e.injOn hx hy h))
    exact ⟨e.source ∩ e ⁻¹' u,e.source ∩ e ⁻¹' v,e.isOpen_inter_preimage hu,
      e.isOpen_inter_preimage hv,⟨hx,hu'⟩,⟨hy,hv'⟩,
      (hd.preimage e).mono inter_subset_right inter_subset_right⟩
  obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation hb
  exact ⟨_,_,hu.preimage hc,hv.preimage hc,hu',hv',hd.preimage _⟩

theorem manifold [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    (h : Holomorphic A B t) : IsComplexManifold (atlas A B t c h).object := by
  let := countable_total t c
  let := separated_total t c (projection A B t c h).continuous
  exact (atlas A B t c h).manifold

end BundleAtlas

end ANNS.ChapterIII.ComplexGeometry
