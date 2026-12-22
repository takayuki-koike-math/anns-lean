module

public import ANNS.ChapterIII.QuotientModelArrow
public import ANNS.ChapterIII.BasisInverse

/-! # A reduced analytic realization of a topological quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open OkaSpace Oka.Grauert.AnalyticSpace
set_option backward.defeqAttrib.useBackward true
variable {R T : LocRingSpC}

open Basis.QuotientBasis

variable {q : R.space → Y}

/-- A model on the specified quotient, with a holomorphic projection and
local holomorphic sections passing through each point upstairs. -/
structure Model (R : LocRingSpC) (q : R.space → Y) where
  obj : LocRingSpC
  complex : IsComplexSpace obj
  reduced : Reduced obj
  proj : R ⟶ obj
  identify : obj.space ≃ₜ Y
  agrees : ∀ x, identify (proj.val.base x) = q x
  sections : ∀ x : R.space, ∃ (U : Opens obj.space) (h : proj.val.base x ∈ U)
    (s : Basis.QuotientBasis.Section proj.val.base U), s.back.val.base ⟨_,h⟩ = x

def Motion (R : LocRingSpC) (q : R.space → Y) : Prop :=
  ∀ x y, q x = q y → ∃ d : R ⟶ R, d.val.base x = y ∧ ∀ z,q (d.val.base z) = q z

theorem moves (h : IsComplexSpace R) (hr : Reduced R)
    {m : TopCat.of R.space ⟶ TopCat.of Y} (a : Motion R m) :
    Moves (ReducedFunctions.functions h hr) m := by
  intro x y hx
  obtain ⟨d,hd,he⟩ := a x y hx
  refine ⟨d.val.base,⟨Oka.Grauert.Map.ofPull ?_⟩,hd,he⟩
  intro V s
  exact ⟨d.val.c.app (op V) s,fun z => LocRingSpC.remark_3_95 d (V:=V) z s⟩

end ANNS.ChapterIII.SteinCover.QuotientModel
