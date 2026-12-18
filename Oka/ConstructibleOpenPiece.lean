module

public import Oka.ConstructibleGeneric
public import Oka.ComponentsStable

/-! On each analytic subset a constructible function is locally constant off a closed subset of smaller dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

theorem Stratified.open_piece (s : Stratified X H) (a : AnalyticSubset X.A E) :
    ∃ F, AnalyticSubset X.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧
      ∀ x ∈ E \ F, ∀ᶠ z in 𝓝 x, z ∈ E → H z = H x := by
  let I := components X.A E
  have g (P : I) := s.generic P.property.1.1 P.property.1.2.1
  choose b L t l _ k using g
  have r : LocallyFinite L :=
    Components.shrink _ (locally_finite X.atlas a) L (fun i => (l i).1)
  refine ⟨_,Components.boundary_analytic L r t X.atlas a,
    Components.boundary_le L _ _,Components.dense_layer L r t X.atlas a,?_⟩
  intro x hx
  obtain ⟨P,z,_,e⟩ := Components.stable L r t X.atlas a hx
  let i : I := ⟨P,z⟩
  have j : ∀ᶠ y in 𝓝 x, y ∈ E → H y = b i := by
    filter_upwards [e] with y hy h
    exact k i y ⟨(hy h).1,fun w => (l i).2 (((hy h).2.2 i).mp w)⟩
  filter_upwards [j] with y hy h
  exact (hy h).trans (j.self_of_nhds hx.1).symm
end Oka.Grauert.AnalyticSpace.Constructible
