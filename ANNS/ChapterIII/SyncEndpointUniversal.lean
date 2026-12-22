module

public import ANNS.ChapterIII.SyncEndpointCriterion

/-! # ANNS III.2.71–72. Factoring compatible families through the actual endpoints -/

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

variable [Nonempty ι]

theorem source_lift (a : OrderedBlowups π Z) (f : Monotone cuts)
    (h : ∀ t ∈ a.changes ⊤, ∃ i, t ∈ cuts i)
    (g : ∀ i, S ⟶ (a.level (cuts i)).obj)
    (e : ∀ i j (l : i ≤ j), g j ≫ a.map (f l) = g i) :
    ∃! v : S ⟶ T, ∀ i, v ≫ a.fromSource (cuts i) = g i := by
  let s : Cone (a.upperDiagram f) := {
    pt := S
    π := {
      app := fun i => g i.unop
      naturality := by
        intro i j l
        change 𝟙 S ≫ g j.unop = g i.unop ≫ a.map (f (leOfHom l.unop))
        rw [Category.id_comp]
        exact (e _ _ (leOfHom l.unop)).symm } }
  obtain ⟨p⟩ := (a.source_iff f).mpr h
  exact ⟨p.lift s,fun i => p.fac s (op i),fun _ w => p.uniq s _ (fun i => w i.unop)⟩

theorem target_desc (a : OrderedBlowups π Z) (f : Antitone cuts)
    (h : ∀ t ∈ a.changes ⊤, ∃ i, t ∉ cuts i)
    (g : ∀ i, (a.level (cuts i)).obj ⟶ S)
    (e : ∀ i j (l : i ≤ j), a.map (f l) ≫ g j = g i) :
    ∃! v : R ⟶ S, ∀ i, (a.level (cuts i)).proj ≫ v = g i := by
  let s : Cocone (a.lowerDiagram f) := {
    pt := S
    ι := {
      app := fun i => g i
      naturality := by
        intro i j l
        change a.map (f (leOfHom l)) ≫ g j = g i ≫ 𝟙 S
        rw [Category.comp_id]
        exact e _ _ (leOfHom l) } }
  obtain ⟨p⟩ := (a.target_iff f).mpr h
  exact ⟨p.desc s,p.fac s,fun _ w => p.uniq s _ w⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
