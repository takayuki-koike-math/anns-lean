module

public import ANNSUedaBridge.AnalyticNeighborhoodProposition
public import ANNS.ChapterIII.FiniteExceptionalSets
public import ANNS.ChapterIII.IdentityIdealPull

/-! # ANNS IV.1.13. Point models of reduced analytic spaces -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

/-- The full subcategory of reduced complex spaces used in IV.1.13–14. -/
abbrev reducedSpaces : ObjectProperty CpxSp := fun X => Reduced X.obj

abbrev RedCpxSp := reducedSpaces.FullSubcategory

namespace RedCpxSp

abbrev ofSpace (R : LocRingSpC) (r : IsComplexSpace R) (h : Reduced R) : RedCpxSp :=
  ⟨CpxSp.ofSpace R r,h⟩

abbrev forget : RedCpxSp ⥤ LocRingSpC := reducedSpaces.ι ⋙ CpxSp.inclusion

def fullyFaithful : forget.FullyFaithful :=
  reducedSpaces.fullyFaithfulι.comp CpxSp.definition_2_35

variable (A : RedCpxSp)

abbrev X := A.obj.obj

theorem complex : IsComplexSpace A.X := A.obj.property
theorem reduced : Reduced A.X := A.property

/-- Example IV.1.13, using the full vanishing ideal of the point. -/
abbrev atPoint (x : A.X.space) : ANM where
  X := A.X
  complex := A.complex
  reduced := A.reduced
  I := vanishing A.X {x}
  coherent := theorem_2_163 A.complex (Modification.one_analytic A.complex x)

variable {A} (x : A.X.space)

theorem point_support : (A.atPoint x).support = {x} :=
  support_vanishing (Modification.one_analytic A.complex x)

theorem point_radical : (A.atPoint x).radical = (A.atPoint x).I := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [ANM.radical_at]
  exact Ideal.IsRadical.radical (vanishing_radical A.X {x} p)

theorem point_center_support : (A.atPoint x).radical.support = {x} :=
  (A.atPoint x).radical_support.trans (point_support x)

theorem point_stalk :
    (A.atPoint x).I.atPoint x = IsLocalRing.maximalIdeal (LocalRing A.X x) :=
  Dimension.point_ideal x

end RedCpxSp
end
end ANNS.ChapterIV