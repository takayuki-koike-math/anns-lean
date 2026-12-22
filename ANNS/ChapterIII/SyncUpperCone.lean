module

public import ANNS.ChapterIII.SyncUpperLift

/-! # ANNS III.2.71–72. The cone of projections to an increasing family of cuts -/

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

def upperDiagram (a : OrderedBlowups π Z) (f : Monotone cuts) : ιᵒᵖ ⥤ LocRingSpC where
  obj i := (a.level (cuts i.unop)).obj
  map h := a.map (f (leOfHom h.unop))
  map_id _ := a.identity _
  map_comp p q := (a.compose (f (leOfHom q.unop)) (f (leOfHom p.unop))).symm

def upperCone (a : OrderedBlowups π Z) (f : Monotone cuts) : Cone (a.upperDiagram f) where
  pt := (a.level (⨆ i, cuts i)).obj
  π := {
    app := fun i => a.map (le_iSup cuts i.unop)
    naturality := by
      intro i j h
      change 𝟙 _ ≫ a.map (le_iSup cuts j.unop) =
        a.map (le_iSup cuts i.unop) ≫ a.map (f (leOfHom h.unop))
      rw [Category.id_comp,a.compose] }

theorem upper_cone_lift [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts)
    (s : Cone (a.upperDiagram f)) :
    ∃! v : s.pt ⟶ (a.upperCone f).pt, ∀ i, v ≫ (a.upperCone f).π.app i = s.π.app i := by
  obtain ⟨v,hv,w⟩ := a.upper_lift f (S := s.pt) (fun i => s.π.app (op i))
    (fun _ _ l => s.w (homOfLE l).op)
  exact ⟨v,fun j => hv j.unop,fun u hu => w u (fun j => hu (op j))⟩

/-- No ambient assumption about existence of arbitrary limits is needed. -/
def upperLimit [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts) :
    IsLimit (a.upperCone f) where
  lift s := (a.upper_cone_lift f s).choose
  fac s i := (a.upper_cone_lift f s).choose_spec.left i
  uniq s m h := (a.upper_cone_lift f s).choose_spec.right m h

theorem upper_has_limit [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts) :
    HasLimit (a.upperDiagram f) := ⟨⟨a.upperCone f,a.upperLimit f⟩⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
