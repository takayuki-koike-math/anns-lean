module

public import ANNS.ChapterIII.TopDegreeDensities
public import ANNS.ChapterIII.UniformDolbeaultEstimate
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # ANNS III.2.111. The canonical contraction between the two global L² spaces -/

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

theorem embed_decreases (he : Dominates g' g) (u : Tests P n q) :
    ‖embed g' h n q u‖ ≤ ‖embed g h n q u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← embed_integral,← embed_integral,integral_change g g']
  have hi := (point_integrable g' h (Or.inl (test_compact u)) (v := u.val)).re
  exact integral_mono ((integrable_change g g').mp hi)
    (point_integrable g h (Or.inl (test_compact u))).re (formula_185_point g h g' he (test_degree u))

theorem extends_contraction {D E F : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (j : D →ₗ[ℂ] E) (k : D →ₗ[ℂ] F)
    (hd : DenseRange j) (hn : ∀ v,‖k v‖ ≤ ‖j v‖) :
    ∃ T : E →L[ℂ] F,(∀ v,T (j v) = k v) ∧ ∀ w,‖T w‖ ≤ ‖w‖ := by
  have he : ∀ x,‖k x‖ ≤ 1 * ‖j x‖ := by simpa only [one_mul]
  exact ⟨k.extendOfNorm j,LinearMap.extendOfNorm_eq hd ⟨1,he⟩,
    fun w ↦ (LinearMap.norm_extendOfNorm_apply_le hd 1 he w).trans_eq (one_mul _)⟩

theorem extends_embed (he : Dominates g' g) (q : ℕ) :
    ∃ T : L2Forms g h n q →L[ℂ] L2Forms g' h n q,
      (∀ v,T (embed g h n q v) = embed g' h n q v) ∧ ∀ w,‖T w‖ ≤ ‖w‖ :=
  extends_contraction (D := Tests P n q) (E := L2Forms g h n q) (F := L2Forms g' h n q)
    (embed g h n q) (embed g' h n q) (embed_dense g h n q) (embed_decreases g h g' he)

def changeL2 (he : Dominates g' g) (q : ℕ) : L2Forms g h n q →L[ℂ] L2Forms g' h n q :=
  (extends_embed g h g' he q).choose

theorem changeL2_apply (he : Dominates g' g) (u : Tests P n q) :
    changeL2 g h g' he q (embed g h n q u) = embed g' h n q u :=
  (extends_embed g h g' he q).choose_spec.1 u

theorem norm_changeL2 (he : Dominates g' g) (u : L2Forms g h n q) :
    ‖changeL2 g h g' he q u‖ ≤ ‖u‖ :=
  (extends_embed g h g' he q).choose_spec.2 u

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
