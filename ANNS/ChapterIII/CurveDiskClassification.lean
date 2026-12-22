module

public import ANNS.ChapterIII.CurveDiskExclusion

/-! # ANNS III.2.178. The disk case and the exact remaining noncompact uniformization step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

open ANNS.Projective
open scoped LinearAlgebra.Projectivization

open DeRham ANNS.AlgebraicTopology
open scoped ContinuousMap

open TranslationCurve ANNS.ChapterIII.FiberExpansion


open Atlas Tangent

/-- Only the noncompact alternative in III.2.176 on this particular surface.
Demailly, Complex Analytic and Differential Geometry, VIII (11.12)–(11.13). -/
def OpenUniformization {Y : Type} [TopologicalSpace Y] (B : Atlas Y) : Prop :=
  ¬CompactSpace Y → Nonempty (B.Biholo line) ∨ Nonempty (B.Biholo diskAtlas)

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p)

include b in
theorem genus_gt_one_of_disk [SimplyConnectedSpace Y]
    (h : Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)) :
    1 < genus A := by
  obtain ⟨e⟩ := h
  have h0 : genus A ≠ 0 := fun he => by
    let _ := (genus_zero_iff_compact_cover b hp).mp he
    exact disk_noncompact e.toHomeomorph.compactSpace
  have h1 : genus A ≠ 1 := fun he => by
    obtain ⟨f⟩ := (lemma_2_178_one b hp).mp he
    exact disk_not_plane ⟨f.symm.trans e⟩
  omega

include b in
theorem lemma_2_178_disk [SimplyConnectedSpace Y]
    (h : OpenUniformization (Lift.atlas A hp.isLocalHomeomorph)) :
    1 < genus A ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas) := by
  refine ⟨fun hg => ?_,genus_gt_one_of_disk b hp⟩
  have hn : ¬CompactSpace Y := fun hc => by
    have hz := (genus_zero_iff_compact_cover b hp).mpr hc
    omega
  exact (h hn).resolve_left (fun he => by
    have ho := (lemma_2_178_one b hp).mpr he
    omega)

include b in
omit [CompactSpace X] [ConnectedSpace X] in
theorem theorem_2_176 [SimplyConnectedSpace X] (h : OpenUniformization A) :
    Nonempty (A.Biholo (ProjectiveAtlas.standard 1)) ∨
    Nonempty (A.Biholo line) ∨ Nonempty (A.Biholo diskAtlas) := by
  by_cases hc : CompactSpace X
  · exact .inl (theorem_2_176_compact b)
  exact .inr (h hc)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
