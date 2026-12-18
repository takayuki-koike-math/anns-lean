module

public import Oka.RelativeFlatnessGraph

/-! The nonflat locus of a coherent sheaf relative to any morphism of complex analytic spaces is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem chart_parameters {V : Opens (Coordinates.space I)} (p : OpenPart.space V) :
    HasParameters ((OpenPart.space V).LocalRing p) (Fintype.card I) :=
  move_parameters (RingEquiv.ofBijective _ ((OpenPart.immersion V).stalk p))
    (coordinate_parameters I _)

theorem embeddable_nonflat (h : Coordinates.Embeddable X) (f : X ⟶ Y) (m : Coherent X.R M) :
    AnalyticSubset X.A (nonflat f M) := by
  obtain ⟨I,i,V,j,c⟩ := h
  obtain ⟨U,l,b,rfl⟩ := graph_factor c f
  have a := second_regular (OpenPart.space V) Y (Fintype.card I) chart_parameters
  exact closed_nonflat b (a.open_source (OpenPart.immersion U)) m

theorem analytic (f : X ⟶ Y) (m : Coherent X.R M) :
    AnalyticSubset X.A (nonflat f M) := by
  intro x
  obtain ⟨U,hx,t⟩ := Coordinates.locally_embeddable x
  have a := embeddable_nonflat t (OpenPart.inclusion U ≫ f) (Open.coherent U m)
  rw [open_nonflat] at a
  obtain ⟨V,hv,n,s,r⟩ := a (⟨x,hx⟩ : U)
  refine ⟨Open.up U V,⟨⟨x,hx⟩,hv,rfl⟩,n,s,?_⟩
  rintro ⟨_,z,hz,rfl⟩
  exact r ⟨z,hz⟩

theorem isOpen_flat (f : X ⟶ Y) (m : Coherent X.R M) :
    IsOpen {x | FlatOver f.lift M X.scalars x} := by
  rw [← isClosed_compl_iff]
  exact (analytic f m).closed

theorem flat_near (m : Coherent X.R M) (h : FlatOver f.lift M X.scalars x) :
    ∀ᶠ y in 𝓝 x, FlatOver f.lift M X.scalars y :=
  (isOpen_flat f m).mem_nhds h
end Oka.Grauert.AnalyticSpace.RelativeFlatness
