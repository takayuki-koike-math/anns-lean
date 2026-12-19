module

public import ANNS.ChapterIII.CompactTestComparison
public import ANNS.ChapterIII.MaximalTestRange
public import ANNS.ChapterIII.CompleteComparisonEstimate

/-! # ANNS III.2.111. Recovering a solution on the original metric by testing on each compact set -/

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

/-- A cofinal family is only needed separately for each compact set. -/
def Approximable (g : Fundamental.Metric b) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ C : ℝ, 1 < C →
    ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler ∧ Dominates G g ∧
      ∀ x ∈ K, ratio g G x ≤ C

variable (ha : Approximable g) (hp : h.IsPositive) (e : q+1 ≤ n)
    {u : L2Forms g h n (q+1)}

include ha hp

theorem original_test_bound (hi : Integrable (weight g h (gammaSum g h e) u) (dV g))
    (hu : u ∈ (dolbeault g h n (q+1)).ker) (v : Tests P n (q+1)) :
    ‖⟪embed g h n (q+1) v,u⟫_ℂ‖ ^ 2 ≤
      (∫ x,weight g h (gammaSum g h e) u x ∂dV g) * ‖embed g h n q (testB g h n q v)‖ ^ 2 := by
  obtain ⟨K,hk,hv⟩ := test_compact (testB g h n q v)
  let B := ∫ x,weight g h (gammaSum g h e) u x ∂dV g
  have hb : 0 ≤ B := integral_nonneg (gamma_cost_nonneg g h hp e)
  have ht : Tendsto (fun C : ℝ ↦ B * (C * ‖embed g h n q (testB g h n q v)‖ ^ 2))
      (𝓝[>] 1) (𝓝 (B * ‖embed g h n q (testB g h n q v)‖ ^ 2)) := by
    have ht : Continuous (fun C : ℝ ↦ B * (C * ‖embed g h n q (testB g h n q v)‖ ^ 2)) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    simpa only [one_mul] using ht.continuousWithinAt (x := 1) (s := Ioi 1) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with C hC
  obtain ⟨G,hc,hg,he,hl⟩ := ha K hk C hC
  exact (complete_test_bound g h G hc hg hp he e hi hu v).trans
    (mul_le_mul_of_nonneg_left (move_bound g h G he _ hv hl
      (zero_le_one.trans (le_of_lt hC))) hb)

theorem solve_of_approximable (hi : Integrable (weight g h (gammaSum g h e) u) (dV g))
    (hu : u ∈ (dolbeault g h n (q+1)).ker) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,weight g h (gammaSum g h e) u x ∂dV g :=
  maximal_test_range (dolbeaultPair g h n q) (embed_dense g h _ _) (embed_dense g h _ _)
    (integral_nonneg (gamma_cost_nonneg g h hp e)) (original_test_bound g h ha hp e hi hu)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
