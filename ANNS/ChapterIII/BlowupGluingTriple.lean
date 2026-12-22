module

public import ANNS.ChapterIII.BlowupGluingIntersection

/-! # ANNS III.2.71–72. Triple overlaps compute the categorical fibre products of the double overlaps -/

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

variable (P Q B : Piece I)

theorem Piece.enter_open : LocallyRingedSpace.IsOpenImmersion (P.enter Q.region).val :=
  OpenLift.incl_open _ _

attribute [local instance] Piece.enter_open

abbrev Piece.triple : Piece I := P.cut (Q.region ⊓ B.region)

def Piece.fst : (P.triple Q B).obj ⟶ (P.cut Q.region).obj :=
  (P.triple Q B).to (P.cut Q.region) fun _ hx => ⟨hx.1,hx.2.1⟩

def Piece.snd : (P.triple Q B).obj ⟶ (P.cut B.region).obj :=
  (P.triple Q B).to (P.cut B.region) fun _ hx => ⟨hx.1,hx.2.2⟩

theorem Piece.fst_enter : P.fst Q B ≫ P.enter Q.region = P.enter (Q.region ⊓ B.region) := by
  rw [Piece.fst,Piece.enter_eq,Piece.to_comp,Piece.enter_eq]

theorem Piece.snd_enter : P.snd Q B ≫ P.enter B.region = P.enter (Q.region ⊓ B.region) := by
  rw [Piece.snd,Piece.enter_eq,Piece.to_comp,Piece.enter_eq]

abbrev Piece.meet := pullback (P.enter Q.region).val (P.enter B.region).val

theorem Piece.iso_exists :
    ∃ t : (P.triple Q B).obj.space ≅ P.meet Q B,
      t.hom ≫ pullback.fst _ _ = (P.fst Q B).val ∧
      t.hom ≫ pullback.snd _ _ = (P.snd Q B).val := by
  have he : (P.fst Q B).val ≫ (P.enter Q.region).val =
      (P.enter (Q.region ⊓ B.region)).val := congrArg Subtype.val (P.fst_enter Q B)
  have hk : (P.snd Q B).val ≫ (P.enter B.region).val =
      (P.enter (Q.region ⊓ B.region)).val := congrArg Subtype.val (P.snd_enter Q B)
  apply intersection _ _ _ _ (he.trans hk.symm)
  · rw [he]
    exact OpenLift.incl_open _ _
  rw [he,P.enter_range,P.enter_range,P.enter_range]
  exact Subset.refl _

def Piece.identify : (P.triple Q B).obj.space ≅ P.meet Q B := (P.iso_exists Q B).choose

theorem Piece.identify_fst :
    (P.identify Q B).hom ≫ pullback.fst _ _ = (P.fst Q B).val :=
  (P.iso_exists Q B).choose_spec.1

theorem Piece.identify_snd :
    (P.identify Q B).hom ≫ pullback.snd _ _ = (P.snd Q B).val :=
  (P.iso_exists Q B).choose_spec.2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
