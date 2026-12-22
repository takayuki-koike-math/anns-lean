module

public import ANNS.ChapterIII.LighterSections
public import ANNS.ChapterIII.LineL2Maximal
public import ANNS.ChapterIII.CurvatureCost

/-! # ANNS III.2.113. Testing a lighter class in a heavier metric by the pointwise ratio -/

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

def scaledMass (u : L2Forms g h p q) (x : X) : ℝ :=
  h.ratio k x * ‖sectionOf g h u x‖ ^ 2

theorem scaledMass_nonnegative (u : L2Forms g h p q) (x : X) : 0 ≤ scaledMass g h k u x :=
  mul_nonneg (h.ratio_pos k x).le (sq_nonneg _)

theorem lift_point_bound (u : L2Forms g h p q) (v : Tests P p q) (x : X) :
    ‖⟪sectionOf g h u x,atFibre g h p q x (ratioTest k h v)⟫_ℂ‖ ^ 2 ≤
      scaledMass g h k u x * ‖atFibre g k p q x v‖ ^ 2 := by
  rw [ratioTest,scalarTest_point,inner_smul_right,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (h.ratio_pos k x),scaledMass,
    ← lineFibre_apply g h k v x,lineFibre_norm]
  refine (pow_le_pow_left₀ (mul_nonneg (h.ratio_pos k x).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (h.ratio_pos k x).le) 2).trans_eq ?_
  ring

theorem lift_test_bound {u : L2Forms g h p q} (hi : Integrable (scaledMass g h k u) (dV g))
    (v : Tests P p q) :
    ‖⟪u,embed g h p q (ratioTest k h v)⟫_ℂ‖ ^ 2 ≤
      (∫ x,scaledMass g h k u x ∂dV g) * ‖embed g k p q v‖ ^ 2 := by
  obtain ⟨hf,he⟩ := Represents.pair g h (sectionOf_rep g h u)
    (represents_test g h (ratioTest k h v))
  obtain ⟨ht,hh⟩ := Represents.square g k (represents_test g k v)
  rw [← he,← hh]
  exact weighted_cauchy hf hi ht (scaledMass_nonnegative g h k u) (fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (lift_point_bound g h k u v))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
