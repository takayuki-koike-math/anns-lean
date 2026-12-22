module

public import ANNS.ChapterIII.DualMetricTestPairing
public import ANNS.ChapterIII.LowerNormByRatio

/-! # ANNS III.2.111. The loss for a transferred test is at most the volume ratio on its compact support -/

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

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem point_reverse (he : Dominates g' g) {v : P.MixedForm ⊤}
    (hv : P.ofDegree n q v.val) (x : X) :
    (point g h v v x).re ≤ ratio g g' x ^ 2 * (point g' h v v x).re := by
  rw [center_point,center_point]
  exact reverse_norm (g.property.1 _) (g'.property.1 _) (he x) (ratio_det g g' x)
    (h.eval_posDef _ _) (degree_center hv b x)

theorem embed_reverse (he : Dominates g' g) (v : Tests P n q) (hv : Supported v.val K)
    {C : ℝ} (hc : ∀ x ∈ K, ratio g g' x ≤ C) :
    ‖embed g h n q v‖ ^ 2 ≤ C * ‖embed g' h n q v‖ ^ 2 := by
  rw [← embed_integral,← embed_integral,integral_change g g',← integral_const_mul]
  have hi := (point_integrable g' h (Or.inl (test_compact v)) (v := v.val)).re
  refine integral_mono (point_integrable g h (Or.inl (test_compact v))).re
    (((integrable_change g g').mp hi).const_mul _) fun x ↦ ?_
  by_cases hx : x ∈ K
  · refine (point_reverse g h g' he (test_degree v) x).trans ?_
    rw [smul_eq_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x hx)
      (mul_nonneg (ratio_pos _ _ _).le (Complex.nonneg_iff.mp (point_ge _ _ _ _)).1)
  have hz (G : Fundamental.Metric b) : point G h v.val v.val x = 0 :=
    Carried.value_zero G (Supported.pair h (Or.inr hv)) x hx
  simp only [hz,Complex.zero_re,smul_zero,mul_zero,le_refl]

theorem move_bound (he : Dominates g' g) (v : Tests P n q) (hv : Supported v.val K)
    {C : ℝ} (hc : ∀ x ∈ K, ratio g g' x ≤ C) (hc' : 0 ≤ C) :
    ‖embed g' h n q (moveTest g g' v)‖ ^ 2 ≤ C * ‖embed g h n q v‖ ^ 2 := by
  let w := moveTest g g' v
  have hm : ‖embed g' h n q w‖ ^ 2 ≤ ‖embed g h n q v‖ * ‖embed g h n q w‖ := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (⟪embed g' h n q (moveTest g g' v),embed g' h n q w⟫_ℂ).re ≤ _
    rw [move_test_pair]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hz : ‖embed g' h n q w‖ = 0
  · change ‖embed g' h n q w‖ ^ 2 ≤ _
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hc' (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  have ht := pow_le_pow_left₀ (sq_nonneg _) hm 2
  rw [mul_pow] at ht
  rw [← sq]
  refine ht.trans ?_
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (embed_reverse g h g' he w (move_supported g g' hv) hc)
    (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
