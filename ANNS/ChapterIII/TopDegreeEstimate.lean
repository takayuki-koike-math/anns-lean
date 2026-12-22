module

public import ANNS.ChapterIII.CompleteApproximation

/-! # ANNS III.2.111. Sharp top-degree L² estimate in the original, possibly incomplete, metric -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open scoped LinearPMap

/-- Theorem III.2.111. The complete metric may differ from the metric
in both the norm and the eigenvalue sum. The degree here is q+1. -/
theorem theorem_2_111 (hg : g.Kahler)
    (hc : ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler) (hp : h.IsPositive)
    (e : q+1 ≤ n) {u : L2Forms g h n (q+1)}
    (hu : u ∈ (dolbeault g h n (q+1)).ker)
    (hi : Integrable (weight g h (gammaSum g h e) u) (dV g)) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,weight g h (gammaSum g h e) u x ∂dV g := by
  obtain ⟨G,ha,hG⟩ := hc
  exact solve_of_approximable g h (g.approximable G hg hG ha) hp e hi hu

theorem estimate_rep (hg : g.Kahler)
    (hc : ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler) (hp : h.IsPositive)
    (e : q+1 ≤ n) {u : L2Forms g h n (q+1)}
    (hu : u ∈ (dolbeault g h n (q+1)).ker)
    {v : ∀ x,Fibre g h n (q+1) x} (hv : Represents g h u v)
    (hi : Integrable (fun x ↦ ‖v x‖ ^ 2 / gammaSum g h e x) (dV g)) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,‖v x‖ ^ 2 / gammaSum g h e x ∂dV g := by
  have he := weight_congr g h (c := gammaSum g h e) hv
  rw [← integral_congr_ae he]
  exact theorem_2_111 g h hg hc hp e hu (hi.congr he.symm)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
