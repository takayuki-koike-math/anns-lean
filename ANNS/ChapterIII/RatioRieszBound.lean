module

public import ANNS.ChapterIII.LiftMetricTestBound
public import ANNS.ChapterIII.RieszTestExtension

/-! # ANNS III.2.113. Test characterization of a closed ball in a stronger metric -/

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

variable {h k} (e : Lighter h k)

theorem lift_dual {u : L2Forms g h p q} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v : Tests P p q,‖⟪u,embed g h p q (ratioTest k h v)⟫_ℂ‖ ^ 2 ≤
      C * ‖embed g k p q v‖ ^ 2) :
    ∃ x : L2Forms g k p q,lowerL2 g e p q x = u ∧ ‖x‖ ^ 2 ≤ C := by
  let f : Tests P p q →ₗ[ℂ] ℂ :=
    ((InnerProductSpace.toDual ℂ (L2Forms g h p q) u).toLinearMap.comp
      (embed g h p q)).comp (scalarTest (ratio_smooth h k).complex p q)
  have eqf (v : Tests P p q) : f v = ⟪u,embed g h p q (ratioTest k h v)⟫_ℂ := rfl
  obtain ⟨x,hx,hf⟩ := riesz_dense (D := Tests P p q) (E := L2Forms g k p q)
    (embed g k p q) (embed_dense g k p q) f hc
    (fun v ↦ by rw [eqf];exact hb v)
  refine ⟨x,?_,hx⟩
  apply ext_inner_left ℂ
  refine (embed_dense g h p q).induction ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [← lowerL2_pair g e,← inner_conj_symm,hf,eqf,ratio_test_back g,inner_conj_symm]
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)

theorem lift_in_ball {u : L2Forms g h p q} {C : ℝ}
    (hb : ∃ x : L2Forms g k p q,lowerL2 g e p q x = u ∧ ‖x‖ ^ 2 ≤ C)
    (v : Tests P p q) : ‖⟪u,embed g h p q (ratioTest k h v)⟫_ℂ‖ ^ 2 ≤
      C * ‖embed g k p q v‖ ^ 2 := by
  obtain ⟨x,rfl,hx⟩ := hb
  rw [← inner_conj_symm,← lowerL2_pair g e,ratio_test_back g,inner_conj_symm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
