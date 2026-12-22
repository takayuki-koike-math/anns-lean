module

public import ANNS.ChapterIII.BlowupGluingPiece

/-! # ANNS III.2.71–72. Comparison and restriction of local representatives over the base -/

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

variable (P Q B : Piece I) (V : Opens R.space)

def Piece.to (e : P.region ≤ Q.region) : P.obj ⟶ Q.obj :=
  (Q.universal P.proj P.complex P.inv (fun p => e (P.inside p))).choose

@[simp] theorem Piece.to_proj (e : P.region ≤ Q.region) :
    P.to Q e ≫ Q.proj = P.proj :=
  (Q.universal P.proj P.complex P.inv (fun p => e (P.inside p))).choose_spec.1

theorem Piece.unique (e : P.region ≤ Q.region) (u : P.obj ⟶ Q.obj)
    (h : u ≫ Q.proj = P.proj) : u = P.to Q e :=
  (Q.universal P.proj P.complex P.inv (fun p => e (P.inside p))).choose_spec.2 _ h

@[simp] theorem Piece.to_id : P.to P le_rfl = 𝟙 _ :=
  (P.unique P le_rfl _ (Category.id_comp _)).symm

theorem Piece.to_comp (e : P.region ≤ Q.region) (b : Q.region ≤ B.region) :
    P.to Q e ≫ Q.to B b = P.to B (le_trans e b) :=
  P.unique B _ _ (by rw [Category.assoc,Piece.to_proj,Piece.to_proj])

def Piece.cut : Piece I where
  region := P.region ⊓ V
  obj := P.obj.restrict (Pullback.pre P.proj V)
  proj := inclusion P.obj (Pullback.pre P.proj V) ≫ P.proj
  complex := space_out (inclusion P.obj _) P.complex
  inside z := ⟨P.inside _,z.property⟩
  inv := by rw [extend_comp]; exact invertible_pull _ P.inv
  universal := by
    intro S f h hi hf
    let i := inclusion P.obj (Pullback.pre P.proj V)
    obtain ⟨g,hg,hu⟩ := P.universal f h hi (fun x => (hf x).1)
    have he : range g.val.base ⊆ range i.val.base := by
      rw [OpenLift.incl_range]
      rintro _ ⟨z,rfl⟩
      change (g ≫ P.proj).val.base z ∈ V
      rw [hg]
      exact (hf z).2
    refine ⟨OpenLift.factor i g he,?_,?_⟩
    · change OpenLift.factor i g he ≫ i ≫ P.proj = f
      rw [← Category.assoc,OpenLift.factor_comp,hg]
    intro u ev
    let _ := OpenLift.mono i
    apply (cancel_mono i).mp
    rw [OpenLift.factor_comp]
    exact hu _ ((Category.assoc u i P.proj).trans ev)

abbrev Piece.enter : (P.cut V).obj ⟶ P.obj := inclusion P.obj (Pullback.pre P.proj V)

theorem Piece.enter_eq : P.enter V = (P.cut V).to P inf_le_left :=
  (P.cut V).unique P _ _ rfl

theorem Piece.enter_range : range (P.enter V).val.base = P.proj.val.base ⁻¹' (V : Set R.space) :=
  OpenLift.incl_range P.obj _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
