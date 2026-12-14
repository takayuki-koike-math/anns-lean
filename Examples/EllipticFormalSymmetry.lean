module

import ANNS.ChapterI.EllipticFormalAdjoint

/-! I.8.32 and I.8.35, using only a smooth local expression for an equivalent Hilbert product. -/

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

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable [T2Space M]

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

variable [CompactSpace M]

variable [CompleteSpace H]

example (hm : 0 < m) (h : C.IsElliptic Q)
    (hF : C.HasFrameFormula P e)
    (hs : ∀ f g, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) (e (C.sobolevInclusion P 0 g)) =
      inner ℂ (e (C.sobolevInclusion P 0 f)) (e (C.sobolevInclusion P 0 (Q.map g)))) :
    (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q :=
  C.elliptic_hilbert_selfAdjoint P Q e hm h hF hs

example (hm : 0 < m) (h : C.IsElliptic Q)
    (hF : C.HasFrameFormula P e)
    (hs : ∀ f g, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) (e (C.sobolevInclusion P 0 g)) =
      inner ℂ (e (C.sobolevInclusion P 0 f)) (e (C.sobolevInclusion P 0 (Q.map g)))) : IsCompl Q.map.ker Q.map.range :=
  (C.elliptic_hilbert_formal_decomposition P Q e hm h hF hs).2.1
