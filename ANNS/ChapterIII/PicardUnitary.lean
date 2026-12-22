module

public import ANNS.ChapterIII.PicardRealEquivalence
public import ANNS.ChapterIII.UnitaryLineClasses
public import ANNS.ChapterIII.PicardFrameClass

/-! # ANNS III.2.138. Every class in the integral kernel has a unique unitary flat class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation.Dolbeault
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} {A : Atlas Y}
attribute [local instance] complexOnO realOnO towerOnO
attribute [local instance] realBase
variable [CompactSpace Y] [SecondCountableTopology Y] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)


open Potentials.FlatLines (holomorphic_line_iff HasFlatStructure presentation_iff)
variable (h : IsComplexSpace A.object)

include g hg in
theorem unitary_class (L : Classes A.object) (hL : L ∈ Pic0 h) :
    ∃! z, sheafI A.object z = L := by
  obtain ⟨x,hx⟩ := (c1_iff h L).mp hL
  obtain ⟨y,rfl⟩ := (realEquiv g hg).surjective x
  have he : sheafI A.object (onClass _ turn y) = L :=
    (real_to_pic h y).symm.trans hx
  let _ : CompactSpace A.object.space := inferInstanceAs (CompactSpace Y)
  exact ⟨_,he,fun z hz => sheaf_injective h (hz.trans he.symm)⟩

include g hg h in
theorem unitary_bundle (L : HolBundle.Object A 1) (hL : HolBundle.Presentation.c1 (X:=TopCat.of Y) L.data = 0) :
    HasFlatStructure L := by
  apply (holomorphic_line_iff L).mpr
  exact unitary_class g hg h (Line.cl L) ((Manifold.c1_eq L h).trans hL)

include g hg h in
theorem flat_presentation (L : HolBundle.Object A 1) (hL : HolBundle.Presentation.c1 (X:=TopCat.of Y) L.data = 0) :
    ∃ E : HolBundle.Object A 1, Nonempty (L.sheaf ≅ E.sheaf) ∧ E.data.IsUnitaryFlat :=
  (presentation_iff L).mp (unitary_bundle g hg h L hL)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
