module

public import ANNS.ChapterIII.FatouQuadratic

/-! # ANNS III.2.107. Joint approximation in the graph of the maximal derivative and its Hilbert adjoint -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

variable {g h} {k l i j : ℕ}

theorem simultaneous (S : ChernPart g h i j p q) (T : ChernPart g h p q k l)
    (hc : g.Complete) {u : L2Forms g h p q} {v : L2Forms g h k l} {w : L2Forms g h i j}
    (hv : (u,v) ∈ T.toPair.maximal.graph)
    (hw : (u,w) ∈ S.toPair.maximal.adjoint.graph) :
    ∃ a : ℕ → Tests P p q, Tendsto (fun m ↦ embed g h p q (a m)) atTop (𝓝 u) ∧
      Tendsto (fun m ↦ embed g h k l (T.D (a m))) atTop (𝓝 v) ∧
      Tendsto (fun m ↦ embed g h i j (S.B (a m))) atTop (𝓝 w) := by
  rw [chern_adjoint S hc] at hw
  exact chern_joint S T hc u v w
    ((T.toPair.maximal_graph (embed_dense g h k l) u v).mp hv)
    ((S.toPair.dual.maximal_graph (embed_dense g h i j) u w).mp hw)

variable (g h)

theorem simultaneous_dolbeault (hc : g.Complete)
    {u : L2Forms g h p (q+1)} {v : L2Forms g h p (q+2)} {w : L2Forms g h p q}
    (hv : (u,v) ∈ (dolbeault g h p (q+1)).graph)
    (hw : (u,w) ∈ (dolbeault g h p q).adjoint.graph) :
    ∃ a : ℕ → Tests P p (q+1), Tendsto (fun m ↦ embed g h p (q+1) (a m)) atTop (𝓝 u) ∧
      Tendsto (fun m ↦ embed g h p (q+2) (testD P p (q+1) (a m))) atTop (𝓝 v) ∧
      Tendsto (fun m ↦ embed g h p q (testB g h p q (a m))) atTop (𝓝 w) :=
  simultaneous (antiholomorphic g h p q) (antiholomorphic g h p (q+1)) hc hv hw

theorem simultaneous_hol (hc : g.Complete)
    {u : L2Forms g h (p+1) q} {v : L2Forms g h (p+2) q} {w : L2Forms g h p q}
    (hv : (u,v) ∈ (chernHol g h (p+1) q).graph)
    (hw : (u,w) ∈ (chernHol g h p q).adjoint.graph) :
    ∃ a : ℕ → Tests P (p+1) q, Tendsto (fun m ↦ embed g h (p+1) q (a m)) atTop (𝓝 u) ∧
      Tendsto (fun m ↦ embed g h (p+2) q (testH h (p+1) q (a m))) atTop (𝓝 v) ∧
      Tendsto (fun m ↦ embed g h p q (testHB g P p q (a m))) atTop (𝓝 w) :=
  simultaneous (ChernPart.holomorphic g h p q) (ChernPart.holomorphic g h (p+1) q) hc hv hw

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
