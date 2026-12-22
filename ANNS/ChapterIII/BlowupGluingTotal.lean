module

public import ANNS.ChapterIII.BlowupGluingFamily

/-! # ANNS III.2.71–72. The glued space over the base restricts to each given piece on the entire inverse image -/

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

def total : LocRingSpC where
  space := glued P
  scalar := OverBase.scalar (R := R) (descend P)
  residue_surj x := by
    obtain ⟨i,z,rfl⟩ := covered P x
    exact OverBase.residue (descend P) (leg P i) (P i).proj (leg_descend P i) z

def projection : total P ⟶ R := ⟨descend P,fun _ => rfl⟩

def enter (i : ι) : (P i).obj ⟶ total P :=
  ⟨leg P i,OverBase.constants (descend P) (leg P i) (P i).proj (leg_descend P i)⟩

theorem enter_open (i : ι) : LocallyRingedSpace.IsOpenImmersion (enter P i).val :=
  leg_open P i

theorem enter_proj (i : ι) : enter P i ≫ projection P = (P i).proj :=
  Subtype.ext (leg_descend P i)

theorem enter_base (i : ι) (p : (P i).obj.space) :
    (projection P).val.base ((enter P i).val.base p) = (P i).proj.val.base p :=
  congrArg (fun f : (P i).obj ⟶ R => f.val.base p) (enter_proj P i)

theorem cover (z : (total P).space) : ∃ (i : ι) (p : (P i).obj.space), (enter P i).val.base p = z :=
  covered P z

theorem enter_range (i : ι) :
    range (enter P i).val.base = (projection P).val.base ⁻¹' ((P i).region : Set R.space) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    rw [mem_preimage,enter_base]
    exact (P i).inside p
  intro hz
  obtain ⟨j,p,rfl⟩ := cover P z
  rw [mem_preimage,enter_base] at hz
  let y : ((P j).cut (P i).region).obj.space := ⟨p,hz⟩
  exact ⟨((P i).enter (P j).region).val.base (((P j).swap (P i)).val.base y),
    congrArg (fun u : ((P j).cut (P i).region).obj.space ⟶ glued P => u.base y)
      (overlap P j i)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
