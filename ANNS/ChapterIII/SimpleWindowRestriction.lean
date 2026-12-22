module

public import ANNS.ChapterIII.SimpleWindowComponent

/-! # ANNS III.2.72. Detecting the ambient germ of a component on large opens -/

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

open IdentityGluing.OpenRestriction

/-- For an analytic component B, the germ of B at a prescribed point is
the germ of one component on every sufficiently large open window.
We first use the intrinsic space of B, then compare it with the ambient
components by maximality and the identity theorem. -/
theorem trace_component_window (h : IsComplexSpace T) {D B : Set T.space}
    (hd : AnalyticSubset T D) (hb : B ∈ components T D)
    (j : R ⟶ T) (hj : Topology.IsEmbedding j.val.base) (ej : range j.val.base = B)
    (k : IsComplexSpace R) (hi : Branches.GloballyIrreducible R) (x : R.space) :
    ∃ K : Set T.space, IsCompact K ∧ j.val.base x ∈ K ∧
      ∀ U : Opens T.space, K ⊆ (U : Set T.space) →
      ∀ y : (T.restrict U).space, (inclusion T U).val.base y = j.val.base x →
      ∃ Z ∈ components (T.restrict U) ((inclusion T U).val.base ⁻¹' D),
        ∀ᶠ z in 𝓝 y, (inclusion T U).val.base z ∈ B ↔ z ∈ Z := by
  obtain ⟨C,hc,hx,w⟩ := component_window k hi x
  refine ⟨j.val.base '' C,hc.image hj.continuous,⟨x,hx,rfl⟩,?_⟩
  intro U hu y hy
  let i := inclusion T U
  let V := Cartier.Pullback.pre j U
  let v := inclusion R V
  have hv : C ⊆ (V : Set R.space) := image_subset_iff.mp hu
  let t : (R.restrict V).space := ⟨x,hv hx⟩
  obtain ⟨A,ha,hn⟩ := w V hv t rfl
  have hr : range (v ≫ j).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨p,rfl⟩
    exact p.property
  let f := OpenLift.factor i (v ≫ j) hr
  have ef : f ≫ i = v ≫ j := OpenLift.factor_comp _ _ hr
  have eq (p : (R.restrict V).space) : i.val.base (f.val.base p) =
      j.val.base (v.val.base p) := congrArg (fun u : R.restrict V ⟶ T => u.val.base p) ef
  have jb (a : R.space) : j.val.base a ∈ B := ej ▸ mem_range_self a
  have sub (p : (R.restrict V).space) : f.val.base p ∈ i.val.base ⁻¹' D := by
    rw [mem_preimage,eq]
    exact hb.1.2.2 (jb _)
  obtain ⟨Z,hZ,haz⟩ := component_for_image (space_out i h) (space_out v k)
    f ha (analytic_preimage hd i) sub
  have germ : ∀ᶠ z in 𝓝 (j.val.base x), z ∈ B → z ∈ i.val.base '' Z := by
    have emb := hj.comp (embedding v).isEmbedding
    rw [emb.isInducing.nhds_eq_comap] at hn
    obtain ⟨W,hw,hwa⟩ := mem_comap.mp hn
    have ho : W ∈ 𝓝 (j.val.base x) := hw
    filter_upwards [ho,U.isOpen.mem_nhds (hu ⟨x,hx,rfl⟩)] with z hz hU hzB
    rw [← ej] at hzB
    obtain ⟨a,rfl⟩ := hzB
    let p : (R.restrict V).space := ⟨a,hU⟩
    exact ⟨f.val.base p,haz (hwa (show (j.val.base ∘ v.val.base) p ∈ W from hz)),eq p⟩
  obtain ⟨F,hF,hzf⟩ := component_over (i := i) h hd hZ
  have bf : B ⊆ F := by
    apply hb.1.2.1.identity h hb.1.1 hF.1.1 (jb x)
    filter_upwards [germ] with z hz hzB
    obtain ⟨a,ha',rfl⟩ := hz hzB
    exact hzf.1.2.2 ha'
  have fb : F ⊆ B := hb.2 hF.1 bf
  refine ⟨Z,hZ,?_⟩
  have ev : ∀ᶠ z in 𝓝 (i.val.base y), z ∈ B → z ∈ i.val.base '' Z := by
    rw [hy]
    exact germ
  filter_upwards [(embedding i).continuous.continuousAt.eventually ev] with z hz
  exact ⟨fun a => (embedding i).injective.mem_set_image.mp (hz a),
    fun a => fb (hzf.1.2.2 a)⟩

/-- A compact witness for the germ of an arbitrary irreducible component
of an analytic subset, including at a singular point. -/
theorem component_germ_window (h : IsComplexSpace T) {D B : Set T.space}
    (hd : AnalyticSubset T D) (hb : B ∈ components T D) {p : T.space} (hp : p ∈ B) :
    ∃ K : Set T.space, IsCompact K ∧ p ∈ K ∧
      ∀ U : Opens T.space, K ⊆ (U : Set T.space) →
      ∀ y : (T.restrict U).space, (inclusion T U).val.base y = p →
      ∃ Z ∈ components (T.restrict U) ((inclusion T U).val.base ⁻¹' D),
        ∀ᶠ z in 𝓝 y, (inclusion T U).val.base z ∈ B ↔ z ∈ Z := by
  let J := vanishing T B
  let x : J.object.space := ⟨p,(support_vanishing hb.1.1).ge hp⟩
  have e : range J.inclusionMap.val.base = B :=
    J.inclusion_range.trans (support_vanishing hb.1.1)
  exact trace_component_window h hd hb J.inclusionMap J.inclusion_closed.isEmbedding e
    (Reduction.canonical h hb.1.1).2.1 ((canonical_iff h hb.1.1).mpr hb.1.2.1) x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
