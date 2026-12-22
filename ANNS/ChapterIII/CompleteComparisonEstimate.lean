module

public import ANNS.ChapterIII.UniformTopCost
public import ANNS.ChapterIII.DualMetricTestPairing

/-! # ANNS III.2.111. A uniform solution estimate in every dominating complete Kähler metric -/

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
open GraphCore L2Existence
open scoped LinearPMap

variable (g' : Fundamental.Metric b) (hc : g'.Complete) (hg : g'.Kahler)
    (hp : h.IsPositive) (he : Dominates g' g) (e : q+1 ≤ n)
    {u : L2Forms g h n (q+1)}

include hc hg hp

theorem complete_comparison (hi : Integrable (weight g h (gammaSum g h e) u) (dV g))
    (hu : u ∈ (dolbeault g h n (q+1)).ker) :
    ∃ f,(f,changeL2 g h g' he (q+1) u) ∈ (dolbeault g' h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,weight g h (gammaSum g h e) u x ∂dV g := by
  obtain ⟨f,hf,hb,_⟩ := (minimal_solution g' h hc hg (change_closed g h g' he hu)
    (uniform_cost g h g' hp he e hi)).exists
  rw [HodgeVolume.integral_div] at hb
  exact ⟨f,hf,hb⟩

include he in
theorem complete_test_bound (hi : Integrable (weight g h (gammaSum g h e) u) (dV g))
    (hu : u ∈ (dolbeault g h n (q+1)).ker) (v : Tests P n (q+1)) :
    ‖⟪embed g h n (q+1) v,u⟫_ℂ‖ ^ 2 ≤
      (∫ x,weight g h (gammaSum g h e) u x ∂dV g) *
      ‖embed g' h n q (moveTest g g' (testB g h n q v))‖ ^ 2 := by
  obtain ⟨f,hf,hb⟩ := complete_comparison g h g' hc hg hp he e hi hu
  rw [← move_pair g h g' he,(weak_iff g' h _ _).mp hf,move_testB]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
