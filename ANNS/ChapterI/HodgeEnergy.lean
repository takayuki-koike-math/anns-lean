module

public import ANNS.ChapterI.HodgeLaplacian
public import ANNS.ChapterI.HodgeFormalAdjunction

/-! # ANNS I.8.61 — polarized energy formula with compact support in either input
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)

include hμ in
theorem upper_energy (u v : Forms A p)
    (h : (A.formCover (Fin p)).TestOn univ u ∨ (A.formCover (Fin p)).TestOn univ v) :
    G.pair μ ((delta G Γ p).map ((derivative A Γ p).map u)) v =
      G.pair μ ((derivative A Γ p).map u) ((derivative A Γ p).map v) :=
  (paired_dagger G hμ (derivative A Γ p) _ v (h.imp (derivative A Γ p).test id)).symm

include hμ in
theorem lower_energy (u v : Forms A (p+1))
    (h : (A.formCover (Fin (p+1))).TestOn univ u ∨ (A.formCover (Fin (p+1))).TestOn univ v) :
    G.pair μ ((derivative A Γ p).map ((delta G Γ p).map u)) v =
      G.pair μ ((delta G Γ p).map u) ((delta G Γ p).map v) := by
  rw [← G.pair_swap μ v,paired_dagger G hμ _ _ _ (h.symm.imp id (delta G Γ p).test),G.pair_swap]
  rfl

include hμ in
theorem energy_zero (u v : Forms A 0)
    (h : (A.formCover (Fin 0)).TestOn univ u ∨ (A.formCover (Fin 0)).TestOn univ v) :
    G.pair μ ((laplacian G Γ 0).map u) v =
      G.pair μ ((derivative A Γ 0).map u) ((derivative A Γ 0).map v) :=
  upper_energy G Γ hμ u v h

include hμ in
theorem energy (u v : Forms A (p+1))
    (h : (A.formCover (Fin (p+1))).TestOn univ u ∨ (A.formCover (Fin (p+1))).TestOn univ v) :
    G.pair μ ((laplacian G Γ (p+1)).map u) v =
      G.pair μ ((derivative A Γ (p+1)).map u) ((derivative A Γ (p+1)).map v) +
      G.pair μ ((delta G Γ p).map u) ((delta G Γ p).map v) := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  refine Eq.trans (G.pair_add μ
    (h.imp (fun hu ↦ (delta G Γ (p+1)).test ((derivative A Γ (p+1)).test hu)) id)
    (h.imp (fun hu ↦ (derivative A Γ p).test ((delta G Γ p).test hu)) id)) ?_
  exact congrArg₂ (· + ·) (upper_energy G Γ hμ u v h) (lower_energy G Γ hμ u v h)

end ANNS.Hodge
