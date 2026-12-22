module

public import ANNS.ChapterIII.SyncLowerLift

/-! # ANNS III.2.71–72. The actual infimum level as a colimit of locally ringed spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
variable {ι : Type*} [Preorder ι] {cuts : ι → LowerSet ℚ}
variable [IsDirectedOrder ι]

namespace OrderedBlowups

def lowerDiagram (a : OrderedBlowups π Z) (f : Antitone cuts) : ι ⥤ LocRingSpC where
  obj i := (a.level (cuts i)).obj
  map h := a.map (f (leOfHom h))
  map_id _ := a.identity _
  map_comp p q := (a.compose (f (leOfHom q)) (f (leOfHom p))).symm

def lowerCocone (a : OrderedBlowups π Z) (f : Antitone cuts) : Cocone (a.lowerDiagram f) where
  pt := (a.level (⨅ i, cuts i)).obj
  ι := {
    app := fun i => a.map (iInf_le cuts i)
    naturality := by
      intro i j h
      change a.map (f (leOfHom h)) ≫ a.map (iInf_le cuts j) =
        a.map (iInf_le cuts i) ≫ 𝟙 _
      rw [Category.comp_id,a.compose] }

theorem lower_cocone_desc [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    (s : Cocone (a.lowerDiagram f)) :
    ∃! v : (a.lowerCocone f).pt ⟶ s.pt, ∀ i, (a.lowerCocone f).ι.app i ≫ v = s.ι.app i :=
  a.lower_desc f (S := s.pt) (fun i => s.ι.app i) (fun _ _ l => s.w (homOfLE l))

def lowerColimit [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts) :
    IsColimit (a.lowerCocone f) where
  desc s := (a.lower_cocone_desc f s).choose
  fac s i := (a.lower_cocone_desc f s).choose_spec.left i
  uniq s m h := (a.lower_cocone_desc f s).choose_spec.right m h

theorem lower_has_colimit [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts) :
    HasColimit (a.lowerDiagram f) := ⟨⟨a.lowerCocone f,a.lowerColimit f⟩⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
