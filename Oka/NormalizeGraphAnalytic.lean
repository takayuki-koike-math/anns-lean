module

public import Oka.NormalizeGraphDensity

/-! The coordinate image is analytic at every branch, as a germ of a graph closure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x)
variable {d : V → ℂ} {F : I → V → ℂ} (y : pre (projection A) U)
variable (e : Equations A u G d F y.val.base)

variable [T2Space X] [LocallyCompactSpace X]

include h t y e in
theorem image_graph (a : Atlas A) :
    ∀ᶠ z in 𝓝 (chartMap A U u G y), z ∈ closure (rationalGraph Z d F) ↔
      z ∈ range (chartMap A U u G) := by
  filter_upwards [closure_near_mono (graph_near_range h y e a), chart_closed_near h t y,
    range_near_graph h t y e a] with z i j k using ⟨j ∘ i,k⟩

include h t y in
theorem image_analytic [FiniteDimensional ℂ V] (a : Atlas A) :
    AnalyticSetAt (range (chartMap A U u G)) (chartMap A U u G y) := by
  have hy : y.val.base ∈ U := y.property
  have m := h ⟨_,hy⟩
  obtain ⟨d,F,r⟩ := m.equations a (t ⟨_,hy⟩).weak
  exact Third.analytic_congr
    (analytic_rational_closure m.analytic r.1 r.2.1 (fun i => y.val.val (G i)))
    (image_graph h t y r a)
end Oka.Grauert.Normalize
