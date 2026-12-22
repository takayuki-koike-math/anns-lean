module

public import ANNS.ChapterIII.QuotientModelSpace

/-! # Prescribing the starting point of a holomorphic lift. -/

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

theorem through (e : IsLocalHomeomorph m) (x : X) :
    ∃ (V : Opens Y) (h : m x ∈ V) (s : Inverse m V), s.back ⟨_,h⟩ = x := by
  let r := e.localInverseAt x
  let V : Opens Y := ⟨r.source,r.open_source⟩
  let b : C(↥V,X) := ⟨fun y => r y,
    r.continuousOn.comp_continuous continuous_subtypeVal fun y => y.property⟩
  have hb (y : V) : m (b y) = y.val :=
    e.apply_localInverseAt_of_mem (x:=x) y.property
  exact ⟨V,e.apply_self_mem_localInverseAt_source,⟨b,hb⟩,e.localInverseAt_apply_self⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem inverse_at (h : IsComplexSpace R) (hr : Reduced R)
    {m : TopCat.of R.space ⟶ TopCat.of Y}
    (e : IsLocalHomeomorph m) (hs : Surjective m)
    (a : Moves (ReducedFunctions.functions h hr) m)
    (b : Oka.Grauert.Atlas (target (ReducedFunctions.functions h hr) e.isOpenMap hs))
    (p : R ⟶ object (ofReduced b)) (hp : ∀ x, p.val.base x = m x) (x : R.space) :
    ∃ (U : Opens (object (ofReduced b)).space) (hx : p.val.base x ∈ U)
      (s : Basis.QuotientBasis.Section p.val.base U), s.back.val.base ⟨_,hx⟩ = x := by
  obtain ⟨V,hx,s,he⟩ := through e x
  obtain ⟨g,hg⟩ := fromOpen (V:=V) h hr b s.arrow (s.analytic e hs a)
  have h₁ (y : V) : p.val.base (g.val.base y) = y.val := by
    rw [hp,hg]
    exact s.right _
  have h₂ : p.val.base x ∈ V := by rw [hp]; exact hx
  refine ⟨V,h₂,⟨g,h₁⟩,?_⟩
  exact (hg ⟨_,h₂⟩).trans ((congrArg s.back (Subtype.ext (hp x))).trans he)

end ANNS.ChapterIII.SteinCover.QuotientModel
