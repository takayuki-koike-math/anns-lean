module

public import ANNS.ChapterIII.CutoffTailPairing
public import ANNS.ChapterIII.ErrorEstimateLimit

/-! # ANNS III.2.113. The graph estimate for compactly supported tests, including a tail bound -/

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

open DisplayProbe DisplayProbe.ChernPart

variable {ρ m w : X → ℝ} {u : L2Forms g h p (q+1)} (E : Exhaustion g P) (i : ℕ)

omit [T2Space X] in
theorem tail_nonnegative (hm : ∀ x,0 ≤ m x) : 0 ≤ tailMass g E m i :=
  integral_nonneg fun x ↦ mul_nonneg ((tail_bound g E i).nonneg x) (hm x)

theorem localized_test_bound (hg : g.Kahler) (hu : CostWithError g h u ρ m w)
    (v : Tests P p (q+1)) :
    ‖⟪u,embed g h p (q+1) v⟫_ℂ‖ ≤ allowance (∫ x,ρ x ∂dV g)
      (tailMass g E m i) (radius i) ‖embed g h p (q+1) v‖
      ‖embed g h p (q+2) (testD P p (q+1) v)‖ ‖embed g h p q (testB g h p q v)‖
      (defect g h (localized (E.terms i) w) (embed g h p (q+1) v)) := by
  have h₁ := cutoff_tail g h E i hu.mass hu.positive hu.dominates v
  have h₂ := error_estimate g h hg hu (cutTest g E i v)
  rw [defect_cut] at h₂
  let a := ⟪u,embed g h p (q+1) v⟫_ℂ
  let b := ⟪u,embed g h p (q+1) (cutTest g E i v)⟫_ℂ
  have ht := norm_add_le (a-b) b
  rw [sub_add_cancel] at ht
  refine ht.trans (add_le_add (Real.le_sqrt_of_sq_le h₁) (Real.le_sqrt_of_sq_le (h₂.trans ?_)))
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg hu.nonneg)
  exact add_le_add_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (cutoff_dolbeault g h E i v) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (cutoff_transpose g h E i v) 2)) _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
