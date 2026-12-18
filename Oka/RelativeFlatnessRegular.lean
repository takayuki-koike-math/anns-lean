module

public import Oka.RelativeFlatnessOpen

/-! Analyticity of the nonflat locus for a flat map with locally constant regular fibre dimension. -/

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

def RegularFamily (f : X ⟶ Y) : Prop :=
  ∀ x : X, ∃ n : ℕ, ∀ᶠ z in 𝓝 x, RegularAt f n z

theorem family_of_all (h : ∀ x : X, RegularAt f n x) : RegularFamily f :=
  fun _ => ⟨n,Eventually.of_forall h⟩

theorem RegularFamily.open_source (a : RegularFamily f) {j : W ⟶ X} (h : OpenImmersion j) :
    RegularFamily (j ≫ f) := by
  intro w
  obtain ⟨n,t⟩ := a (j.base w)
  refine ⟨n,?_⟩
  filter_upwards [(j.base.hom.continuous.continuousAt (x := w)).eventually t] with z u
  exact RegularAt.open_source h u

theorem regular_nonflat (a : RegularFamily f) (m : Coherent X.R M) :
    AnalyticSubset X.A (nonflat f M) := by
  apply FibreDimension.analytic_on_stein
  intro U H
  rw [← open_nonflat]
  apply analytic_iff_equations.mpr
  intro z
  obtain ⟨n,t⟩ := a.open_source (OpenPart.immersion U) z
  exact nonflat_equations H (Open.coherent U m) t

theorem regular_flat_near (a : RegularFamily f) (m : Coherent X.R M)
    (h : FlatOver f.lift M X.scalars x) : ∀ᶠ z in 𝓝 x, FlatOver f.lift M X.scalars z := by
  have t : x ∈ (nonflat f M)ᶜ := fun e => e h
  filter_upwards [(regular_nonflat a m).closed.isOpen_compl.mem_nhds t] with z u
  exact of_not_not u
end Oka.Grauert.AnalyticSpace.RelativeFlatness
