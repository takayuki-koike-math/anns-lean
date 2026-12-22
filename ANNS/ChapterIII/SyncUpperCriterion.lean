module

public import ANNS.ChapterIII.SyncEffectiveBounds

/-! # ANNS III.2.71–72. Which collections of earlier levels recover a given level as a limit? -/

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

def upperAt (a : OrderedBlowups π Z) (f : Monotone cuts) (h : ∀ i, cuts i ≤ C) :
    Cone (a.upperDiagram f) where
  pt := (a.level C).obj
  π := {
    app := fun i => a.map (h i.unop)
    naturality := by
      intro i j l
      change 𝟙 _ ≫ a.map (h j.unop) = a.map (h i.unop) ≫ a.map (f (leOfHom l.unop))
      rw [Category.id_comp,a.compose] }

theorem upper_comparison [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts)
    (h : ∀ i, cuts i ≤ C) :
    (a.upperLimit f).lift (a.upperAt f h) = a.map (iSup_le h) := by
  apply (a.upperLimit f).hom_ext
  intro i
  rw [IsLimit.fac]
  exact (a.compose (le_iSup cuts i.unop) (iSup_le h)).symm

/-- C need not be the exact supremum. It suffices, and is necessary, to
reach each step in C that actually changes the space. -/
theorem upper_iff [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts)
    (h : ∀ i, cuts i ≤ C) :
    Nonempty (IsLimit (a.upperAt f h)) ↔
      ∀ t ∈ a.changes ⊤, t ∈ C → ∃ i, t ∈ cuts i := by
  rw [← a.upper_gap h,← a.upper_comparison f h]
  constructor
  · rintro ⟨q⟩
    exact (q.conePointUniqueUpToIso (a.upperLimit f)).isIso_hom
  intro w
  exact ⟨IsLimit.ofPointIso (a.upperLimit f)⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
