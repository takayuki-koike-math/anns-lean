module

public import ANNS.ChapterIII.IncreasingSequence
public import ANNS.ChapterIII.LiftToHeavierMetric

/-! # ANNS III.2.113. Lower semicontinuity for bounded varying-metric sequences -/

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

variable {h k} {C : ℝ}

theorem lift_limit (e : Lighter h k) {u : ℕ → L2Forms g h p q} {v : L2Forms g h p q}
    (hu : Tendsto u atTop (𝓝 v)) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in atTop,∃ w,lowerL2 g e p q w = u i ∧ ‖w‖ ^ 2 ≤ C) :
    ∃ w,lowerL2 g e p q w = v ∧ ‖w‖ ^ 2 ≤ C := by
  apply lift_dual g e hc
  intro t
  exact le_of_tendsto ((hu.inner (tendsto_const_nhds (x :=
    embed g h p q (ratioTest k h t)))).norm.pow 2) (hb.mono fun _ hi ↦ lift_in_ball g e hi t)

variable {a : ℕ → P.Metric} {s : P.SingularMetric} (ha : IncreasesTo g a s)

theorem lift_all {u : ∀ i,L2Forms g (a i) p q} {v : L2Forms g (a 0) p q}
    (hu : Tendsto (fun i ↦ lowerL2 g (ha.mono (Nat.zero_le i)) p q (u i)) atTop (𝓝 v))
    (hb : ∀ i,‖u i‖ ^ 2 ≤ C) (j : ℕ) :
    ∃ w,lowerL2 g (ha.mono (Nat.zero_le j)) p q w = v ∧ ‖w‖ ^ 2 ≤ C := by
  refine lift_limit g _ hu ((sq_nonneg _).trans (hb 0)) ?_
  filter_upwards [eventually_ge_atTop j] with i hji
  exact ⟨lowerL2 g (ha.mono hji) p q (u i),
    lowerL2_trans g (ha.mono (Nat.zero_le j)) (ha.mono hji) (u i),
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g _ (u i)) 2).trans (hb i)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
