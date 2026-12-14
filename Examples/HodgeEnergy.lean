module

import ANNS.ChapterI.HodgeHarmonic

/-! ANNS I.8.60–61. The principal symbol and the harmonic criterion on the same form complex. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS Hodge SmoothBundle.CoordinateCover BundleConnection EllipticLocal
open scoped ContDiff Manifold

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
attribute [local instance] altNorm altComplex
variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable (G : Geometry A)
variable [T2Space M] (Γ : Atlas A)

example (p : ℕ) (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ)
    (v : DualFormBundle.Fiber (E := Chart n) B (Fin p) x) :
    (A.formCover (Fin p)).realPrincipalSymbol (laplacian G Γ p).toPDE x ξ v = -(‖ξ‖^2) • v :=
  laplacian_symbol G Γ p x ξ v

example (u : Forms A (p+1)) (hu : (A.formCover (Fin (p+1))).TestOn univ u) :
    (laplacian G Γ (p+1)).map u = 0 ↔
      (derivative A Γ (p+1)).map u = 0 ∧ (delta G Γ p).map u = 0 :=
  harmonic_iff G Γ u hu
