module

public import ANNS.ChapterIII.BlowupGluingTriple

/-! # ANNS III.2.71–72. The transition maps satisfy the cocycle condition for arbitrary triples -/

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

attribute [local instance] Piece.enter_open

def Piece.swap : (P.cut Q.region).obj ⟶ (Q.cut P.region).obj :=
  (P.cut Q.region).to (Q.cut P.region) fun _ hx => ⟨hx.2,hx.1⟩

def Piece.rotate : (P.triple Q B).obj ⟶ (Q.triple B P).obj :=
  (P.triple Q B).to (Q.triple B P) fun _ hx => ⟨hx.2.1,hx.2.2,hx.1⟩

theorem Piece.swap_id : P.swap P = 𝟙 _ := (P.cut P.region).to_id

theorem Piece.swap_proj :
    P.swap Q ≫ Q.enter P.region ≫ Q.proj = P.enter Q.region ≫ P.proj :=
  (P.cut Q.region).to_proj (Q.cut P.region) _

theorem Piece.rotate_snd :
    P.rotate Q B ≫ Q.snd B P = P.fst Q B ≫ P.swap Q := by
  rw [Piece.rotate,Piece.snd,Piece.fst,Piece.swap,Piece.to_comp,Piece.to_comp]

theorem Piece.cycle :
    P.rotate Q B ≫ Q.rotate B P ≫ B.rotate P Q = 𝟙 _ := by
  unfold Piece.rotate
  rw [Piece.to_comp,Piece.to_comp,Piece.to_id]

def Piece.turn : P.meet Q B ⟶ Q.meet B P :=
  (P.identify Q B).inv ≫ (P.rotate Q B).val ≫ (Q.identify B P).hom

theorem Piece.turn_snd :
    P.turn Q B ≫ pullback.snd _ _ = pullback.fst _ _ ≫ (P.swap Q).val := by
  apply (cancel_epi (P.identify Q B).hom).mp
  simp only [Piece.turn,Category.assoc,Iso.hom_inv_id_assoc,Piece.identify_snd]
  rw [← Category.assoc,Piece.identify_fst]
  exact congrArg Subtype.val (P.rotate_snd Q B)

theorem Piece.turn_cycle : P.turn Q B ≫ Q.turn B P ≫ B.turn P Q = 𝟙 _ := by
  have he : (P.rotate Q B).val ≫ (Q.rotate B P).val ≫ (B.rotate P Q).val = 𝟙 _ :=
    congrArg Subtype.val (P.cycle Q B)
  simp only [Piece.turn,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (Q.rotate B P).val,← Category.assoc (P.rotate Q B).val,he,
    Category.id_comp,Iso.inv_hom_id]

theorem Piece.diagonal : IsIso (P.enter P.region).val := by
  have h : P.region ≤ (P.cut P.region).region := le_inf le_rfl le_rfl
  refine ⟨(P.to (P.cut P.region) h).val,?_,?_⟩
  · apply congrArg Subtype.val (a₁ := P.enter P.region ≫ P.to (P.cut P.region) h)
      (a₂ := 𝟙 _)
    rw [Piece.enter_eq,Piece.to_comp,Piece.to_id]
  apply congrArg Subtype.val (a₁ := P.to (P.cut P.region) h ≫ P.enter P.region)
    (a₂ := 𝟙 _)
  rw [Piece.enter_eq,Piece.to_comp,Piece.to_id]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
