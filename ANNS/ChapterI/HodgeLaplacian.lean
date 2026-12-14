module

public import ANNS.ChapterI.HodgeAdjoint
public import ANNS.ChapterI.HodgeLocalLaplacian

/-! # ANNS I.8.60 — Hodge Laplacian with a connection on the actual form bundle

The degree-zero operator has only the upper differential. The connection need not preserve the metric and need not be flat.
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

def delta (p : ℕ) : Operator A (p+1) p 1 := dagger G (derivative A Γ p)

def laplacian : (p : ℕ) → Operator A p p 2
  | 0 => (delta G Γ 0).comp (derivative A Γ 0)
  | p+1 => ((delta G Γ (p+1)).comp (derivative A Γ (p+1))).plus
      ((derivative A Γ p).comp (delta G Γ p))

theorem laplacian_matrix (p : ℕ) (j : A.Index) :
    (laplacian G Γ p).matrix j =
      laplaceMatrix (Γ.matrix j) (fun a ↦ G.block a j) p := by
  cases p <;> rfl

theorem laplacian_coordinate_symbol (p : ℕ) (j : A.Index) {x : M}
    (hx : x ∈ (A.chart j).source) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ)
    (v : Column n r p) :
    symbol ((laplacian G Γ p).toPDE.coefficients j) (A.chart j x)
      (realCovector (tuple (cotangent A j x ξ))) v = -(‖ξ‖^2) • v := by
  rw [Operator.toPDE_symbol _ _ ((A.chart j).map_source hx),laplacian_matrix]
  exact G.chart_laplacian (Γ.matrix j) p j hx ξ v

theorem laplacian_symbol (p : ℕ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ)
    (v : DualFormBundle.Fiber (E := Chart n) B (Fin p) x) :
    (A.formCover (Fin p)).realPrincipalSymbol (laplacian G Γ p).toPDE x ξ v = -(‖ξ‖^2) • v := by
  let C := A.formCover (Fin p)
  let j := (C.covers x).choose
  have hx := (C.covers x).choose_spec
  let L := (C.trivialization j).symmₗ ℂ x
  let R := (C.trivialization j).linearMapAt ℂ x
  change L (symbol ((laplacian G Γ p).toPDE.coefficients j) (A.chart j x)
    (realCovector (tuple (cotangent A j x ξ))) (R v)) = _
  rw [laplacian_coordinate_symbol G Γ p j hx ξ (R v),L.map_smul_of_tower]
  exact congrArg (-(‖ξ‖^2) • ·)
    ((C.trivialization j).symmₗ_linearMapAt (C.source_subset j hx) v)

end ANNS.Hodge
