module

public import Oka.AnalyticSpaceEquationsPull
public import Oka.AnalyticSpaceCoordinatesChart
public import Oka.AnalyticSpaceOpenRestriction

/-! Every point on a closed subspace of an open set in affine space has a neighbourhood defined by finitely many equations on a smaller open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]

/-- A neighbourhood is the full zero space of finitely many equations on an open set of a finite-dimensional affine space. -/
def EquationChart (X : AnalyticSpace) (x : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (V : Opens (space I))
    (J : Type) (_ : Fintype J) (v : J → Coeff (OpenPart.space V).R ⊤)
    (i : (zeroIdeal v).space ⟶ X), OpenImmersion i ∧ x ∈ Set.range i.base

theorem EquationChart.map {x : X} (e : EquationChart X x)
    {i : X ⟶ Y} (h : OpenImmersion i) : EquationChart Y (i.base x) := by
  obtain ⟨I,t,V,J,u,v,j,g,p,rfl⟩ := e
  exact ⟨I,t,V,J,u,v,j ≫ i,h.comp g,p,rfl⟩

theorem EquationChart.of_inverse {V : Opens (space I)} {F : ClosedIdeal Y}
    {g : OpenPart.space V ⟶ Y} (h : OpenImmersion g)
    (v : J → Coeff (OpenPart.space V).R ⊤) (k : F.inverse g = zeroIdeal v)
    (p : F.space) (m : F.inclusion.base p ∈ Set.range g.base) : EquationChart F.space p := by
  have d : ∃ i : (F.inverse g).space ⟶ F.space, OpenImmersion i ∧ p ∈ Set.range i.base :=
    ⟨F.map g,open_inverse g F h,in_image g F p m⟩
  rw [k] at d
  exact ⟨I,inferInstance,V,J,inferInstance,v,d⟩

theorem equation_chart_closed {V : Opens (space I)} (F : ClosedIdeal (OpenPart.space V))
    (p : F.space) : EquationChart F.space p := by
  let y : V := F.inclusion.base p
  obtain ⟨U,o,J,t,v,k⟩ := F.finite y
  let W := Stein.Open.up V U
  have l : W ≤ V := Stein.Open.up_le V
  let g := OpenPart.restrict l
  have r : ∀ x, g.base x ∈ U := by
    intro x
    rw [show g.base x = _ from OpenPart.restrict_base l x]
    exact (Stein.Open.up_mem V _).mp x.property
  refine EquationChart.of_inverse (g := g) (OpenPart.restrict_open l) _
    (inverse_equations g r k) p ?_
  let z : W := ⟨y.val,(Stein.Open.up_mem V y).mpr o⟩
  exact ⟨z,(OpenPart.restrict_base l z).trans (Subtype.ext rfl)⟩
end Oka.Grauert.AnalyticSpace.Coordinates
