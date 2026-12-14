module

import ANNS.ChapterI.EllipticDistributionBundle

/-! ANNS I.8.40 for a distributional section on a possibly noncompact manifold. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS SmoothBundle SmoothBundle.CoordinateCover
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

variable {m : ℕ} (Q : C.DifferentialOperator m)
    (T : C.DistributionSection) (s : C.compatible)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

example (hell : C.IsElliptic Q) (h : C.DistributionAction Q T s) :
    ∃! u : C.compatible,T = C.asDistribution u ∧ Q.map u = s :=
  C.elliptic_distribution_regular Q T s hell h

example (u : C.compatible) : C.DistributionAction Q (C.asDistribution u) s ↔ Q.map u = s :=
  C.distribution_action_smooth_iff Q s u
