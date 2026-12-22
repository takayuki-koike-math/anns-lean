module

public import ANNS.ChapterIII.BlowupGluingUniversal

/-! # ANNS III.2.71–72. Global blow-ups of locally finitely generated ideals on reduced complex spaces -/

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

variable {Z : Set R.space}

/-- The local generators can have unbounded lengths. -/
theorem existence (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) : Admits I := by
  choose P hx hp r using pieces h hr hi hd
  have c : Covers P := fun x => ⟨x,hx x⟩
  exact ⟨_,projection P,modification P h hr (analytic_support I hi) hd c hp r,universal P h c⟩

theorem center (h : IsComplexSpace R) (hr : Reduced R)
    (hz : AnalyticSubset R Z) (hd : Dense Zᶜ) : Admits (vanishing R Z) :=
  existence h hr (finite_vanishing h hz) (by rw [support_vanishing hz]; exact hd)

theorem stage (h : IsComplexSpace R) (hr : Reduced R)
    (hz : Smooth R Z) (hd : Dense Zᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π Z ∧ Over π Z ∧ BlowsUp (vanishing R Z) π :=
  (center h hr hz.1 hd).stage hz

theorem singular_step (h : IsComplexSpace R) (hr : Reduced R)
    (hz : Smooth R Z) (hs : Z ⊆ Reduction.singular R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π (Reduction.singular R) 1 ∧ Over π Z ∧ BlowsUp (vanishing R Z) π := by
  obtain ⟨T,π,a,b,d⟩ := stage h hr hz ((dense_outside h hr).mono (compl_subset_compl.mpr hs))
  exact ⟨T,π,.single a hs,b,d⟩

theorem support_step (h : IsComplexManifold R)
    (hi : LocallyFinitelyGenerated I.asModule) (hn : NonzeroOnComponents I)
    (hz : Smooth R Z) (hs : Z ⊆ I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π I.support 1 ∧ Over π Z ∧ BlowsUp (vanishing R Z) π := by
  obtain ⟨T,π,a,b,d⟩ := stage (example_2_31_i h) (Components.manifold_reduced h) hz
    ((hn.dense h hi).mono (compl_subset_compl.mpr hs))
  exact ⟨T,π,.single a hs,b,d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
