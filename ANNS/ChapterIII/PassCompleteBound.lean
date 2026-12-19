module

public import ANNS.ChapterIII.TopDegreeEstimate

/-! # ANNS III.2.113. Transfer of any uniform complete-metric bound to the original metric -/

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

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

theorem pass_complete_bound (ha : Approximable g) {B : ℝ} (hb : 0 ≤ B)
    {u : L2Forms g h n (q+1)}
    (htest : ∀ G : Fundamental.Metric b, G.Complete → G.Kahler → ∀ he : Dominates G g,
      ∀ t : Tests P n (q+1),
        ‖⟪embed G h n (q+1) t,changeL2 g h G he (q+1) u⟫_ℂ‖ ^ 2 ≤
          B * ‖embed G h n q (testB G h n q t)‖ ^ 2) :
    ∃ f,(f,u) ∈ (dolbeault g h n q).graph ∧ ‖f‖ ^ 2 ≤ B := by
  apply maximal_test_range (dolbeaultPair g h n q) (embed_dense g h n q)
    (embed_dense g h n (q+1)) hb
  intro v
  change ‖⟪embed g h n (q+1) v,u⟫_ℂ‖ ^ 2 ≤ B * ‖embed g h n q (testB g h n q v)‖ ^ 2
  obtain ⟨K,hk,hv⟩ := test_compact (testB g h n q v)
  have ht : Tendsto (fun C : ℝ ↦ B * (C * ‖embed g h n q (testB g h n q v)‖ ^ 2))
      (𝓝[>] 1) (𝓝 (B * ‖embed g h n q (testB g h n q v)‖ ^ 2)) := by
    have ht : Continuous (fun C : ℝ ↦ B * (C * ‖embed g h n q (testB g h n q v)‖ ^ 2)) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    simpa only [one_mul] using ht.continuousWithinAt (x := 1) (s := Ioi 1) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with C hC
  obtain ⟨G,hc,hg,he,hl⟩ := ha K hk C hC
  have hs := htest G hc hg he (moveTest g G v)
  rw [move_pair,move_testB] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (move_bound g h G he _ hv hl
    (zero_le_one.trans (le_of_lt hC))) hb)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
