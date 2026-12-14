module

public import ANNS.ChapterI.HodgeGeometry
public import ANNS.ChapterI.HodgeLaplacianMatrix
public import ANNS.ChapterI.HodgeToPDE

/-! # ANNS I.8.60 — the Riemannian norm in arbitrary coordinates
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

open RiemannianDensity

namespace Geometry

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem block_pair (p : ℕ) (j : A.Index) (y : Chart n) (u v : Column n r p) :
    gramPair (G.block p j y) u v = (coordinateDensity (A.chart j) y : ℂ) *
      let x := (A.chart j).symm y
      let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
      ((G.metric p).form x).inner (L u) (L v) :=
  hermitianBlock_pair _ _ _ _ _

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem chart_laplacian (Y : Potential n r) (p : ℕ) (j : A.Index) {x : M}
    (hx : x ∈ (A.chart j).source) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ)
    (v : Column n r p) :
    (laplaceMatrix Y (fun a ↦ G.block a j) p).principal (A.chart j x)
      (tuple (cotangent A j x ξ)) v = -(‖ξ‖^2) • v := by
  obtain ⟨b,e,hb,he⟩ := G.induced j x hx
  refine (laplaceMatrix_principal Y (fun a ↦ G.block a j) (fun a ↦ G.weight a j)
    ((A.chart j).map_source hx) b e (coordinateDensity (A.chart j) (A.chart j x)) ?_
      (cotangent A j x ξ) p v).trans ?_
  · intro a u w
    rw [G.block_pair]
    refine congrArg ((coordinateDensity (A.chart j) (A.chart j x) : ℂ) * ·) ?_
    let F := fun z : M ↦ let L := ((A.formCover (Fin a)).trivialization j).symmₗ ℂ z
                         ((G.metric a).form z).inner (L u) (L w)
    exact (congrArg F ((A.chart j).left_inv hx)).trans (he a u w)
  · rw [hb ξ]

end Geometry

end ANNS.Hodge
