module

public import ANNS.ChapterIII.LogResolution

/-! # ANNS III.2.71. Restriction of the original ideal and the conditions for principalization. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

abbrev restrict (I : DefiningIdeal R) (U : Opens R.space) :=
  extendIdeal (inclusion R U) I

theorem dense_open (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Dense A) : Dense (i.val.base ⁻¹' A) := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨_,⟨x,hx,rfl⟩,ha⟩ := h.inter_open_nonempty _ (hi.base_open.isOpenMap _ hv) (hn.image _)
  exact ⟨x,hx,ha⟩

theorem restrict_support (I : DefiningIdeal R) (U : Opens R.space) :
    (restrict I U).support = Subtype.val ⁻¹' I.support := extend_support _ _

theorem restrict_nonzero (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (U : Opens R.space) :
    NonzeroOnComponents (restrict I U) := by
  apply nonzero_of_dense (example_2_3_open h U)
  rw [restrict,extend_support,← preimage_compl]
  exact dense_open _ (hn.dense h hi.1)

theorem restrict_coherent (h : IsComplexManifold R) (hi : I.IsCoherent) (U : Opens R.space) :
    (restrict I U).IsCoherent :=
  extend_coherent _ (example_2_31_i (example_2_3_open h U)) hi

theorem extend_restricted (I : DefiningIdeal R) (U : Opens R.space) (π : T ⟶ R.restrict U) :
    extendIdeal π (restrict I U) = extendIdeal (π ≫ inclusion R U) I :=
  (extend_comp _ _ _).symm

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
