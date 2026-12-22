module

public import ANNS.ChapterIII.SyncEndpointMaps

/-! # ANNS III.2.71–72. Diagrams with the resolution space and the original space as vertices -/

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

namespace OrderedBlowups

def sourceCone (a : OrderedBlowups π Z) (f : Monotone cuts) : Cone (a.upperDiagram f) where
  pt := T
  π := {
    app := fun i => a.fromSource (cuts i.unop)
    naturality := by
      intro i j l
      change 𝟙 T ≫ a.fromSource (cuts j.unop) =
        a.fromSource (cuts i.unop) ≫ a.map (f (leOfHom l.unop))
      rw [Category.id_comp,a.source_transition] }

def targetCocone (a : OrderedBlowups π Z) (f : Antitone cuts) : Cocone (a.lowerDiagram f) where
  pt := R
  ι := {
    app := fun i => (a.level (cuts i)).proj
    naturality := by
      intro i j l
      change a.map (f (leOfHom l)) ≫ (a.level (cuts j)).proj =
        (a.level (cuts i)).proj ≫ 𝟙 R
      rw [a.comm,Category.comp_id] }

def sourceComparison (a : OrderedBlowups π Z) (f : Monotone cuts) :
    a.sourceCone f ≅ a.upperAt f (fun _ => le_top) :=
  Cone.ext (vertexIso a.last.symm) (fun _ => rfl)

def targetComparison (a : OrderedBlowups π Z) (f : Antitone cuts) :
    a.lowerAt f (fun _ => bot_le) ≅ a.targetCocone f :=
  Cocone.ext (vertexIso a.first) (fun i => a.first_composite (cuts i))

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
