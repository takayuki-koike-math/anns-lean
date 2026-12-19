module

public import ANNS.ChapterIII.LineHermitianSpectrum

/-! # ANNS III.2.109. Comparison with the actual form-valued matrix of III.2.106 in rank one -/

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

set_option maxRecDepth 4096
open Complex
open scoped Matrix

theorem rank_one_action {G : OneOne.Mat n} {R : OneOne.Mat n}
    (T : Matrix (Fin 1) (Fin 1) (Bidegree.Alg n))
    (ht : ppForm singleRow R = Complex.I • T 0 0) (v : Coeff n 1) :
    fiberA G T v 0 = lineOperator G R (v 0) := by
  change Complex.I • ((T *ᵥ lowerColumn G 1 v) 0 - lower G ((T *ᵥ v) 0)) = _
  rw [lineOperator_apply,ht,smul_mul_assoc,smul_mul_assoc,map_smul,smul_sub]
  simp only [mulVec,dotProduct,Fin.sum_univ_one]
  rfl

theorem line_apply (a : P.Inside U) (z : a.val.domain)
    (v : Coeff a.val.dim 1) :
    fiberA ((a.val.baseMetric g).m z) (thetaValue h a z) v 0 =
      lineOperator ((a.val.baseMetric g).m z) (curvatureMatrix h a.val z) (v 0) := by
  apply rank_one_action
  rw [curvature_pp,map_smul]
  rfl

theorem monomial_action (a : P.Inside U) (z : a.val.domain)
    (d : Coframe ((a.val.baseMetric g).m z) (curvatureMatrix h a.val z))
    (J : Positivity.Index p a.val.dim) (K : Positivity.Index q a.val.dim)
    {v : Coeff a.val.dim 1} {c : ℂ}
    (hv : back d.B (v 0) = c • monomial J K) :
    fiberA ((a.val.baseMetric g).m z) (thetaValue h a z) v =
      ((selected d.γ J + selected d.γ K - ∑ i,d.γ i : ℝ) : ℂ) • v := by
  funext i
  fin_cases i
  change fiberA _ _ _ 0 = _
  rw [line_apply]
  exact d.monomial J K c hv

theorem fiber_scale (G : OneOne.Mat n) (M : OneOne.Mat r)
    (v w : Coeff n r) (c : ℂ) : fiber G M (c • v) w = c * fiber G M v w := by
  simp only [fiber,Pi.smul_apply,metricGram,map_smul,gram_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
