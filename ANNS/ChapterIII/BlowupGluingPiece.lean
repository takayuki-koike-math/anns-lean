module

public import ANNS.ChapterIII.BlowupGeneratorsStage

/-! # ANNS III.2.71–72. Local representatives of the blow-up functor on opens in a common base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open Product (Admits)
open ANNS.ChapterIII.Coherence
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : DefiningIdeal R}

/-- A representative above one open of the base. Maps into it are tested on
all complex spaces, including those with nilpotents. -/
structure Piece (I : DefiningIdeal R) where
  region : Opens R.space
  obj : LocRingSpC
  proj : obj ⟶ R
  complex : IsComplexSpace obj
  inside : ∀ x, proj.val.base x ∈ region
  inv : Modules.Invertible (extendIdeal proj I).asModule
  universal : ∀ {T : LocRingSpC} (f : T ⟶ R), IsComplexSpace T →
    Modules.Invertible (extendIdeal f I).asModule → (∀ x, f.val.base x ∈ region) →
    ∃! g : T ⟶ obj, g ≫ proj = f

def Piece.Proper (P : Piece I) : Prop :=
  ∀ K : Set R.space, K ⊆ P.region → IsCompact K → IsCompact (P.proj.val.base ⁻¹' K)

variable {U : Opens R.space} {π : T ⟶ R.restrict U}

def localPiece (d : BlowsUp (extendIdeal (inclusion R U) I) π) : Piece I where
  region := U
  obj := T
  proj := π ≫ inclusion R U
  complex := d.source
  inside p := (show U from π.val.base p).property
  inv := by rw [extend_comp]; exact d.invertible
  universal := by
    intro S f k hi hf
    have hi' : range f.val.base ⊆ range (inclusion R U).val.base := by
      rw [OpenLift.incl_range]
      exact range_subset_iff.mpr hf
    let D : IdentityGluing.Square (inclusion R U) π (π ≫ inclusion R U) :=
      ⟨𝟙 _,iso_open (Iso.refl T),Category.id_comp _,by
        ext x
        exact ⟨fun _ => ⟨π.val.base x,rfl⟩,fun _ => ⟨x,rfl⟩⟩⟩
    exact D.universal d f k hi hi'

theorem localProper (d : BlowsUp (extendIdeal (inclusion R U) I) π)
    (hp : IsProperMap π.val.base) : (localPiece d).Proper := by
  intro K hs hk
  have he : IsCompact ((inclusion R U).val.base ⁻¹' K) := by
    apply (embedding (inclusion R U)).isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by rw [OpenLift.incl_range]; exact hs)]
    exact hk
  exact hp.isCompact_preimage he

theorem pieces (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) (x : R.space) :
    ∃ P : Piece I, x ∈ P.region ∧ P.Proper ∧ Reduced P.obj := by
  obtain ⟨U,hx,_,T,π,a,d⟩ := Product.local_existence h hr hi hd x
  exact ⟨localPiece d,hx,localProper d a.proper,a.sourceReduced⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
