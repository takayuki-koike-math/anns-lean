module

public import ANNS.ChapterIII.SimpleWindowRegular

/-! # ANNS III.2.72. A component containing the entire germ after enlargement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000
set_option maxRecDepth 6500

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Components IdentityGluing Crossings
attribute [local instance] OpenLift.incl_open
variable {R T S : LocRingSpC}

/-- At a prescribed point of an irreducible space, one compact set makes
the whole germ lie in a single component on *every* open containing the set.
Other components of that open need not be absent elsewhere. -/
theorem component_window (h : IsComplexSpace R) (hi : Branches.GloballyIrreducible R)
    (x : R.space) :
    ∃ K : Set R.space, IsCompact K ∧ x ∈ K ∧
      ∀ U : Opens R.space, K ⊆ (U : Set R.space) →
      ∀ y : (R.restrict U).space, (inclusion R U).val.base y = x →
      ∃ A ∈ components (R.restrict U) univ, A ∈ 𝓝 y := by
  obtain ⟨E,he,ec,ke,hn⟩ := compact_regular_core h hi x
  refine ⟨closure E,ke,mem_of_mem_nhds hn,?_⟩
  intro U hu y hy
  let i := inclusion R U
  have k := space_out i h
  have emb := embedding i
  let F := i.val.base ⁻¹' E
  have eq : i.val.base '' F = E := by
    apply image_preimage_eq_of_subset
    rw [OpenLift.incl_range]
    exact subset_closure.trans hu
  have conn : IsConnected F := by
    rw [← eq] at ec
    exact ⟨image_nonempty.mp ec.nonempty,
      emb.isEmbedding.isInducing.isPreconnected_image.mp ec.isPreconnected⟩
  have reg : F ⊆ regularSet (R.restrict U) := by
    intro z hz
    obtain ⟨n,hn'⟩ := (Components.regular_iff h).mp (he hz)
    exact (Components.regular_iff k).mpr ⟨n,(SmoothLocus.open_iff i univ).mp hn'⟩
  obtain ⟨p,hp⟩ := conn.nonempty
  refine ⟨closure (part (R.restrict U) p),closure_maximal k (reg hp),?_⟩
  have e : closure F ∈ 𝓝 y := by
    rw [emb.isEmbedding.closure_eq_preimage_closure_image,eq]
    apply emb.continuous.continuousAt
    rwa [hy]
  exact mem_of_superset e (closure_mono (conn.isPreconnected.subset_connectedComponentIn hp reg))

/-- An irreducible analytic subset of the source whose image is contained
in an analytic set maps into one irreducible component of the latter. -/
theorem component_for_image (h : IsComplexSpace R) (k : IsComplexSpace S)
    (f : S ⟶ R) {A : Set S.space} (ha : A ∈ components S univ)
    {D : Set R.space} (hd : AnalyticSubset R D) (hf : ∀ p, f.val.base p ∈ D) :
    ∃ Z ∈ components R D, A ⊆ f.val.base ⁻¹' Z := by
  let F := fun Z : components R D => f.val.base ⁻¹' Z.val
  have lf : LocallyFinite F := (locally_finite h hd).preimage_continuous f.val.base.hom.continuous
  have cov : A ⊆ ⋃ Z, F Z := by
    intro y _
    obtain ⟨Z,hZ,hz⟩ := mem_sUnion.mp ((Components.cover h hd).ge (hf y))
    exact mem_iUnion.mpr ⟨⟨Z,hZ⟩,hz⟩
  obtain ⟨Z,hZ⟩ := ha.1.2.1.member k ha.1.1 lf
    (fun z => analytic_preimage z.property.1.1 f) cov
  exact ⟨Z.val,Z.property,hZ⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
