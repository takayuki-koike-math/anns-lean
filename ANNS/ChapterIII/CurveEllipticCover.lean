module

public import ANNS.ChapterIII.CurveEllipticGenus
public import ANNS.ChapterIII.CurveCoverTransport

/-! # ANNS III.2.178. Genus one, the plane as universal cover, and elliptic curves -/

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


open Atlas

include b in
theorem plane_of_genus_one (x : X) (h : genus A = 1) :
    ∃ (q : ℂ → X) (hq : IsCoveringMap q),
      q 0 = x ∧ Lift.LocalBiholo A hq.isLocalHomeomorph line := by
  obtain ⟨e⟩ := (genus_one_iff_frame b).mp h
  obtain ⟨S⟩ := TranslationCurve.uniform e
  exact ⟨S.orbit x,S.covering x,S.orbit_zero x,S.uniformize x⟩

include b in
theorem genus_one_iff_elliptic : genus A = 1 ↔ IsElliptic A := by
  refine ⟨fun h => ?_,genus_one_of_elliptic b⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨q,hq,_,ha⟩ := plane_of_genus_one b x h
  exact isElliptic_of_plane hq ha

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (hp : IsCoveringMap p)

include b in
theorem lemma_2_178_one [SimplyConnectedSpace Y] :
    genus A = 1 ↔ Nonempty ((Lift.atlas A hp.isLocalHomeomorph).Biholo line) := by
  constructor
  · intro h
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨q,hq,h0,ha⟩ := plane_of_genus_one b (p y) h
    obtain ⟨e,_,_⟩ := cover_equiv hp hq (Lift.localBiholo A hp.isLocalHomeomorph) ha h0
    exact ⟨e⟩
  rintro ⟨e⟩
  exact genus_one_of_elliptic b (isElliptic_of_plane
    (hp.comp_homeomorph e.symm.toHomeomorph) (change_source hp e.symm))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
