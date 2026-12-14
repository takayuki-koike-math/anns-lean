module

public import ANNS.ChapterI.HodgeLaplacian

/-! # ANNS I.8.60 — strong ellipticity with the sharp constant one
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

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

variable {A} (G : Geometry A)
variable [T2Space M] (Γ : Atlas A)

theorem laplacian_strong (p : ℕ) :
    (A.formCover (Fin p)).IsStronglyElliptic (G.metric p) (m := 1)
      (laplacian G Γ p).toPDE := by
  refine ⟨1,one_pos,?_⟩
  intro x ξ _ v _
  rw [laplacian_symbol G Γ p]
  have hs : -(‖ξ‖^2) • v = ((-(‖ξ‖^2) : ℝ) : ℂ) • v := by
    rw [← Complex.coe_smul]
  rw [hs,((G.metric p).form x).smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    (G.metric p).metricNorm_sq,pow_one,one_mul,mul_one]
  exact le_of_eq (by ring)

theorem laplacian_elliptic (p : ℕ) :
    (A.formCover (Fin p)).IsElliptic (laplacian G Γ p).toPDE := by
  let C := A.formCover (Fin p)
  let Q := (laplacian G Γ p).toPDE
  exact C.positivePrincipal_elliptic (G.metric p) (m := 1) Q
    (C.stronglyElliptic_positive (G.metric p) (m := 1) Q (laplacian_strong G Γ p))

end ANNS.Hodge
