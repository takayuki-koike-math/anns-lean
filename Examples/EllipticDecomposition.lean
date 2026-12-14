module

import ANNS.ChapterI.EllipticDecomposition

/-! I.8.32–34 on a compact manifold. No hypothesis on the Hilbert domain. -/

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
open scoped ComplexOrder

example (hm : 0 < m) (h : C.IsElliptic Q)
    (hs : ∀ f g, inner ℂ (C.sobolevInclusion P 0 (Q.map f)) (C.sobolevInclusion P 0 g) =
      inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map g))) :
    IsClosed (Q.map.range : Set C.compatible) ∧
      (∀ f : C.compatible,f ∈ Q.map.range ↔
        C.sobolevInclusion P 0 f ∈ (C.differentialRealization P Q 0).toFun.range) ∧
      IsCompl Q.map.ker Q.map.range ∧
      ∀ g ∈ Q.map.ker, ∀ f ∈ Q.map.range,
        inner ℂ (C.sobolevInclusion P 0 g) (C.sobolevInclusion P 0 f) = 0 :=
  C.elliptic_decomposition P Q hm h hs

example (hm : 0 < m) (h : C.IsElliptic Q)
    (hs : ∀ f g, inner ℂ (C.sobolevInclusion P 0 (Q.map f)) (C.sobolevInclusion P 0 g) =
      inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map g)))
    (hp : ∀ f, 0 ≤ inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map f))) :
    ∃ D : ℝ, 0 < D ∧
      (∀ v : C.SobolevSpace P (0+m), C.sobolevToL2 P (0+m) v ∈
        (C.differentialRealization P Q 0).kerᗮ → ‖v‖ ≤ D * ‖C.differentialSobolev P Q 0 v‖) ∧
      EllipticEstimate.reducedSpectrum (C.sobolevToL2 P (0+m)) (C.differentialSobolev P Q 0) ⊆
        Complex.ofReal '' Ici D⁻¹ :=
  C.elliptic_formal_spectralGap P Q hm h hs hp
