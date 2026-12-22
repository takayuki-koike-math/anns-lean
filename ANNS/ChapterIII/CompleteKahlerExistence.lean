module

public import ANNS.ChapterIII.CompleteChernDomains

/-! # ANNS III.2.107. L² solvability on complete Kähler manifolds, formula (180) -/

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

/-- Theorem III.2.107. The positive degree is written as q+1. The proof
does not need the upper bounds on the bidegree (the extra spaces vanish).
The operator is the maximal distributional operator from weak_iff. -/
theorem theorem_2_107 (hc : g.Complete) (hg : g.Kahler)
    {c : ℝ} (hc' : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
  uniform_of_core g h hg (core_of_complete g h hc p q) hc' hb u hu

/-- Formula (180), unpacked in the weak formulation. -/
theorem formula_180 (hc : g.Complete) (hg : g.Kahler)
    {c : ℝ} (hc' : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (u : L2Forms g h p (q+1)) (hu : ∀ a : Tests P p (q+2),
      ⟪embed g h p (q+1) (testB g h p (q+1) a),u⟫_ℂ = 0) :
    ∃ f : L2Forms g h p q,
      (∀ a : Tests P p (q+1), ⟪embed g h p (q+1) a,u⟫_ℂ =
        ⟪embed g h p q (testB g h p q a),f⟫_ℂ) ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 := by
  have hz : u ∈ (dolbeault g h p (q+1)).ker :=
    graph_zero.mp ((weak_iff g h u 0).mpr fun a ↦ by rw [hu a,inner_zero_right])
  obtain ⟨f,hf,hb'⟩ := theorem_2_107 g h hc hg hc' hb u hz
  exact ⟨f,(weak_iff g h f u).mp hf,hb'⟩

theorem compact_existence [CompactSpace X] (hg : g.Kahler)
    {c : ℝ} (hc' : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
  theorem_2_107 g h g.complete_compact hg hc' hb u hu

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
