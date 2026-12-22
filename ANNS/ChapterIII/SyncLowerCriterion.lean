module

public import ANNS.ChapterIII.SyncUpperCriterion

/-! # ANNS III.2.71–72. Which collections of later levels recover a given level as a colimit? -/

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

def lowerAt (a : OrderedBlowups π Z) (f : Antitone cuts) (h : ∀ i, B ≤ cuts i) :
    Cocone (a.lowerDiagram f) where
  pt := (a.level B).obj
  ι := {
    app := fun i => a.map (h i)
    naturality := by
      intro i j l
      change a.map (f (leOfHom l)) ≫ a.map (h j) = a.map (h i) ≫ 𝟙 _
      rw [Category.comp_id,a.compose] }

theorem lower_comparison [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    (h : ∀ i, B ≤ cuts i) :
    (a.lowerColimit f).desc (a.lowerAt f h) = a.map (le_iInf h) := by
  apply (a.lowerColimit f).hom_ext
  intro i
  rw [IsColimit.fac]
  exact (a.compose (le_iInf h) (iInf_le cuts i)).symm

/-- Each nonisomorphic step outside B must be omitted by at least one
member of the decreasing system. No condition on the other steps. -/
theorem lower_iff [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    (h : ∀ i, B ≤ cuts i) :
    Nonempty (IsColimit (a.lowerAt f h)) ↔
      ∀ t ∈ a.changes ⊤, t ∉ B → ∃ i, t ∉ cuts i := by
  rw [← a.lower_gap h,← a.lower_comparison f h]
  constructor
  · rintro ⟨q⟩
    exact ((a.lowerColimit f).coconePointUniqueUpToIso q).isIso_hom
  intro w
  exact ⟨IsColimit.ofPointIso (a.lowerColimit f)⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
