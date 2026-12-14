module

import ANNS.ChapterI.EllipticSmoothRange

/-! I.8.30–32 on a general bundle. No smooth regularity or a priori estimate hypotheses. -/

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

variable (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ)

include hm h in
example (v : (C.differentialRealization P Q k).domain) (f : C.compatible)
    (he : C.differentialRealization P Q k v = C.sobolevInclusion P k f) :
    ∃ g : C.compatible,C.sobolevInclusion P k g = v.val ∧ Q.map g = f :=
  C.elliptic_regular P Q hm h k v f he

include hm h in
example : (C.differentialRealization P Q k).ker = Q.map.ker.map (C.sobolevInclusion P k) :=
  C.elliptic_kernel_eq P Q hm h k

include P hm h in
example : IsClosed (Q.map.range : Set C.compatible) :=
  C.elliptic_smoothRange_closed P Q hm h

include hm h in
example (f : C.compatible) : f ∈ Q.map.range ↔
    C.sobolevInclusion P k f ∈ (C.differentialRealization P Q k).toFun.range :=
  C.elliptic_smoothRange P Q hm h k f

#check EllipticLocal.smooth_limit_of_differences
#check EllipticLocal.local_system_differences
#check SmoothBundle.CoordinateCover.ellipticKernelEquiv
