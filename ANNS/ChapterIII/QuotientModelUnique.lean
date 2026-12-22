module

public import ANNS.ChapterIII.QuotientModelExistence
public import ANNS.ChapterIII.OpenMapLocal

/-! # Effective descent for morphisms from reduced spaces. -/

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

open Resolution.StrictBlowup Resolution.StrictBlowup.Descent
open QuotientCoherence (germAt germAt_res)
open LocRingSpC Modification Resolution.IdentityGluing
attribute [local instance] OpenLift.incl_open

theorem ext_of_reduced (h : IsComplexSpace R) (hr : Reduced R) {f g : R ⟶ T}
    (e : ∀ x, f.val.base x = g.val.base x) : f = g := by
  refine read_ext (ConcreteCategory.hom_ext _ _ e) ?_
  intro D t x hx hy
  let F := (Opens.map f.val.base).obj D
  let G := (Opens.map g.val.base).obj D
  let W := F ⊓ G
  have i : W ≤ F := inf_le_left
  have j : W ≤ G := inf_le_right
  let a : Sections R.space F := f.val.c.app (op D) t
  let b : Sections R.space G := g.val.c.app (op D) t
  have he : R.space.presheaf.map (homOfLE i).op a =
      R.space.presheaf.map (homOfLE j).op b := by
    apply ReducedFunctions.ext h hr
    intro z
    refine (AnalyticGeometry.value_res i a z).trans ?_
    refine (LocRingSpC.remark_3_95 f (V:=D) ⟨z.val,i z.property⟩ t).trans ?_
    have eq : (⟨f.val.base z.val,i z.property⟩ : D) = ⟨g.val.base z.val,j z.property⟩ :=
      Subtype.ext (e z.val)
    refine (congrArg (fun v : D => T.value v t) eq).trans ?_
    exact ((AnalyticGeometry.value_res j b z).trans
      (LocRingSpC.remark_3_95 g (V:=D) ⟨z.val,j z.property⟩ t)).symm
  have hw : x ∈ W := ⟨hx,hy⟩
  rw [read_app,read_app]
  exact (germAt_res (R:=R) i hw a).symm.trans
    ((congrArg (germAt R hw) he).trans (germAt_res j hw b))

end ANNS.ChapterIII.SteinCover.QuotientModel
