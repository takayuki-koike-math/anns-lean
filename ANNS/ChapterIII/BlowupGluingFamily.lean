module

public import ANNS.ChapterIII.BlowupGluingCycle

/-! # ANNS III.2.71–72. Locally ringed gluing data and descent of the morphism to the base -/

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

attribute [local instance] Piece.enter_open
variable {ι : Type} (P : ι → Piece I)

def diagram : LocallyRingedSpace.GlueData.{0} where
  J := ι
  U i := (P i).obj.space
  V b := ((P b.1).cut (P b.2).region).obj.space
  f i j := ((P i).enter (P j).region).val
  f_mono _ _ := LocallyRingedSpace.IsOpenImmersion.mono _
  f_hasPullback _ _ _ := by infer_instance
  f_id i := (P i).diagonal
  t i j := ((P i).swap (P j)).val
  t_id i := congrArg Subtype.val (P i).swap_id
  t' i j k := (P i).turn (P j) (P k)
  t_fac i j k := (P i).turn_snd (P j) (P k)
  cocycle i j k := (P i).turn_cycle (P j) (P k)
  f_open i j := (P i).enter_open (P j)

abbrev glued := (diagram P).toGlueData.glued

abbrev leg (i : ι) : (P i).obj.space ⟶ glued P := (diagram P).toGlueData.ι i

theorem leg_open (i : ι) : LocallyRingedSpace.IsOpenImmersion (leg P i) :=
  (diagram P).ι_isOpenImmersion i

theorem covered (x : glued P) : ∃ (i : ι) (p : (P i).obj.space), (leg P i).base p = x :=
  (diagram P).ι_jointly_surjective x

theorem overlap (i j : ι) :
    ((P i).swap (P j)).val ≫ ((P j).enter (P i).region).val ≫ leg P j =
      ((P i).enter (P j).region).val ≫ leg P i :=
  (diagram P).toGlueData.glue_condition i j

abbrev legs : ∀ i : (diagram P).toGlueData.J, (diagram P).toGlueData.U i ⟶ R.space :=
  fun i => (P i).proj.val

theorem compatible : ∀ a : ι × ι, (diagram P).toGlueData.diagram.fst a ≫ legs P a.1 =
    (diagram P).toGlueData.diagram.snd a ≫ legs P a.2 := by
  rintro ⟨i,j⟩
  rw [GlueData.diagram_snd,Category.assoc]
  exact congrArg Subtype.val ((P i).swap_proj (P j)).symm

def descend : glued P ⟶ R.space :=
  Multicoequalizer.desc (diagram P).toGlueData.diagram R.space (legs P) (compatible P)

theorem leg_descend (i : ι) : leg P i ≫ descend P = (P i).proj.val :=
  Multicoequalizer.π_desc (diagram P).toGlueData.diagram R.space (legs P) (compatible P) i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
