module

public import ANNS.ChapterIII.ComplexSpace

/-! # ANNS III.2.30. Every complex space is locally compact for the given analytic topology -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

def underlyingHomeo (e : R ≅ T) : R.space ≃ₜ T.space :=
  TopCat.homeoOfIso ((LocRingSpC.forget ⋙ LocallyRingedSpace.forgetToTop).mapIso e)

theorem DefiningIdeal.locallyCompact (J : DefiningIdeal R) [LocallyCompactSpace R.space] :
    LocallyCompactSpace J.object.space :=
  J.closed.locallyCompactSpace

theorem QuotientModeledAt.compact_chart (h : QuotientModeledAt R x) :
    ∃ U : Opens R.space, x ∈ U ∧ LocallyCompactSpace U := by
  obtain ⟨U,hx,n,V,J,_,⟨e⟩⟩ := h
  let : LocallyCompactSpace (model V).space := V.isOpen.locallyCompactSpace
  let : LocallyCompactSpace J.object.space := J.locallyCompact
  exact ⟨U,hx,(underlyingHomeo e).isOpenEmbedding.locallyCompactSpace⟩

theorem remark_2_30 (h : IsComplexSpace R) : LocallyCompactSpace R.space := by
  constructor
  intro x N hN
  obtain ⟨U,hx,hU⟩ := (h.chart x).compact_chart
  let p : U := ⟨x,hx⟩
  have hV : Subtype.val ⁻¹' N ∈ 𝓝 p := continuous_subtypeVal.continuousAt hN
  obtain ⟨K,⟨hK,hc⟩,hsub⟩ := (compact_basis_nhds p).mem_iff.mp hV
  have hm := mem_nhds_subtype_iff_nhdsWithin.mp hK
  rw [nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)] at hm
  exact ⟨Subtype.val '' K,hm,image_subset_iff.mpr hsub,hc.image continuous_subtypeVal⟩

abbrev CoherentAnalyticSheaf {R : LocRingSpC}
    (M : SheafOfModules.{0} (structureSheaf R)) := Coherent M

abbrev CoherentAnalyticIdeal (J : DefiningIdeal R) := CoherentAnalyticSheaf J.asModule

end ANNS.ChapterIII.ComplexGeometry
