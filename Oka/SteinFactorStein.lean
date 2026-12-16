module

public import Oka.SteinFactorAmbient

/-! Remmert applied before descent gives an analytic image. A finite frame over a Stein base yields a Stein middle space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}
variable {s : I → C.Global}
open Cartesian
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (u : Map A C j) (v : Map C B k)
variable (h : FullPull A C j) (hj : IsProperMap j) (hk : IsProperMap k)


include a b u v h hj hk

theorem analytic_graph (s : I → C.Global) :
    AnalyticSubset (ambient b I) (range (graph k s)) := by
  let _ : LocallyCompactSpace (affine I) := isClosed_univ.locallyCompactSpace
  have e : range (j ≫ graph k s) = range (graph k s) := by
    ext z
    refine ⟨by rintro ⟨x,rfl⟩; exact ⟨j x,rfl⟩,?_⟩
    rintro ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := h.onto w
    exact ⟨x,rfl⟩
  rw [← e]
  exact remmert_range (graph_map a b u v s).some a (atlas b (euclidean_atlas I))
    ((graph_proper hk s).comp hj)

theorem stein_of_frame (hb : IsStein B) (d : Frame C B k s) : IsStein C := by
  let _ : LocallyCompactSpace (affine I) := isClosed_univ.locallyCompactSpace
  have hs : IsStein (ambient b I) :=
    stein_product b (euclidean_atlas I) hb (euclidean_stein I)
  have he := (d.closed hk).isEmbedding
  exact stein_homeo (range_chart (into a b u h v s) he (d.extends b))
    (hs.induced (analytic_graph a b u v h hj hk s))
end Oka.Grauert.SteinFactor
