module

public import ANNS.ChapterIII.IdentityLogResolution
public import ANNS.ChapterIII.CompactPrincipalization

/-! # ANNS III.2.71–72. Removing the identity gluing hypothesis from principalization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open IdentityGluing Cartier Cartier.Pullback
variable {U V : Opens R.space} {I : DefiningIdeal R}

theorem LocalConstruction.enlarge (b : LocalConstruction I U) (h : IsComplexManifold R)
    (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hs : I.support ⊆ U) (hu : U ≤ V) : LocalConstruction I V := by
  let u := inclusion R U
  let v := inclusion R V
  obtain ⟨j,hj,hjv⟩ := sub_open u v (by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    exact hu)
  have hi : extendIdeal j (restrict I V) = restrict I U := by
    change extendIdeal j (extendIdeal v I) = extendIdeal u I
    rw [← extend_comp,hjv]
  have he : (restrict I V).support ⊆ range j.val.base := by
    rw [restrict,extend_support]
    intro x hx
    let y : (R.restrict U).space := ⟨v.val.base x,hs hx⟩
    exact ⟨y,(embedding v).injective (map_comp j v hjv y)⟩
  have ha : AnalyticSubset (R.restrict V) (restrict I V).support := by
    rw [restrict,extend_support]
    exact analytic_preimage hw v
  have hd' : Dense (restrict I V).supportᶜ := by
    rw [restrict,extend_support,← preimage_compl]
    exact dense_open v hd
  obtain ⟨S,ρ,n,k,t,hp,hn⟩ := b
  have d : Principalized (restrict I U) ρ := ⟨hp,hn⟩
  rw [← hi] at t d
  obtain ⟨G,π,g,a,_⟩ := extend_principalization j (example_2_3_open h V) ha hd' he t k d
  exact ⟨G,π,n,a.smooth,g,a.principal.invertible,a.principal.normal⟩

theorem PrincipalizationInput.withGluing (b : PrincipalizationInput) :
    PrincipalizationWithGluing := by
  intro R h I hi hn C hc
  obtain ⟨U,hu,a⟩ := b h I hi hn C hc
  by_cases hs : I.support ⊆ C
  · exact ⟨⊤,fun _ _ => trivial,fun _ => rfl,
      a.enlarge h (analytic_support I hi.1) (hn.dense h hi.1) (hs.trans hu) le_top⟩
  exact ⟨U,hu,fun hh => False.elim (hs hh),a⟩

theorem principalization_iff_gluing : PrincipalizationInput ↔ PrincipalizationWithGluing :=
  ⟨PrincipalizationInput.withGluing,PrincipalizationWithGluing.local_input⟩

theorem PrincipalizationInput.compact_support (b : PrincipalizationInput)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π :=
  Resolution.compact_support b.withGluing h hi hn hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
