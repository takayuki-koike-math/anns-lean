module

import ANNS.ChapterI.EllipticBundleConsequences

/-! I.8.29 and I.8.33 on a general compact manifold. The only operator hypothesis is ellipticity. -/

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
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [CompactSpace M]

variable (hm : 0 < m) (h : C.IsElliptic Q)

include hm h in
example (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : C.compatible, ‖C.sobolevInclusion P (k+m) f‖ ≤
      c * (‖C.sobolevInclusion P k (Q.map f)‖ + ‖C.sobolevInclusion P k f‖) :=
  C.elliptic_apriori P Q hm h k

include hm h in
example (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : C.SobolevSpace P (k+m),
      C.sobolevLower P (Nat.le_add_right k m) v ∈ (C.differentialRealization P Q k).kerᗮ →
      ‖v‖ ≤ D * ‖C.differentialSobolev P Q k v‖ :=
  C.elliptic_complement P Q hm h k

#check EllipticLocal.frozen_estimate
#check EllipticLocal.principal_neighborhood
#check SmoothBundle.CoordinateCover.elliptic_finite_kernel
#check SmoothBundle.CoordinateCover.elliptic_compactGreen
#check SmoothBundle.CoordinateCover.elliptic_domain_complement
