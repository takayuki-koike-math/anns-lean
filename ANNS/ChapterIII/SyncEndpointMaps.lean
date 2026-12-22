module

public import ANNS.ChapterIII.SyncLowerCriterion

/-! # ANNS III.2.71–72. Projections from the actual resolution space to all intermediate levels -/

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

def vertexIso {v w : Vertex R} (h : v = w) : v.obj ≅ w.obj :=
  eqToIso (congrArg Vertex.obj h)

theorem vertexIso_over {v w : Vertex R} (h : v = w) :
    (vertexIso h).hom ≫ w.proj = v.proj := by
  subst w
  exact Category.id_comp _

def fromSource (a : OrderedBlowups π Z) (C : LowerSet ℚ) : T ⟶ (a.level C).obj :=
  (vertexIso a.last.symm).hom ≫ a.map (show C ≤ ⊤ from le_top)

theorem project_source (a : OrderedBlowups π Z) (C : LowerSet ℚ) :
    a.fromSource C ≫ (a.level C).proj = π := by
  unfold fromSource
  rw [Category.assoc,a.comm]
  exact vertexIso_over a.last.symm

theorem source_transition (a : OrderedBlowups π Z) (h : B ≤ C) :
    a.fromSource C ≫ a.map h = a.fromSource B := by
  unfold fromSource
  rw [Category.assoc,a.compose]

theorem first_projection (a : OrderedBlowups π Z) :
    (vertexIso a.first).hom = (a.level ⊥).proj := by
  exact (Category.comp_id (vertexIso a.first).hom).symm.trans (vertexIso_over a.first)

theorem first_composite (a : OrderedBlowups π Z) (C : LowerSet ℚ) :
    a.map (show ⊥ ≤ C from bot_le) ≫ (vertexIso a.first).hom = (a.level C).proj := by
  rw [a.first_projection,a.comm]

theorem source_modification (a : OrderedBlowups π Z) (C : LowerSet ℚ) :
    Over (a.fromSource C) ((a.level C).proj.val.base ⁻¹' Z) :=
  over_factor (a.proper C) a.target (a.project_source C)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
