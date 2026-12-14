module

public import ANNS.ChapterI.HodgeBundleOperators
public import ANNS.ChapterI.GardingStrongEllipticity

/-! # ANNS I.8.60 — a smooth induced metric and the Riemannian density on each exterior power

Pointwise orthonormal frames are encoded by Parseval's identity for real covectors and by a coefficient gauge. No derivatives of these frames enter the definition.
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

local instance altNorm : ∀ x,NormedAddCommGroup (DualFormBundle.Fiber (E := Chart n) B (Fin p) x) :=
  fun _ ↦ inferInstance
local instance altComplex : ∀ x,NormedSpace ℂ (DualFormBundle.Fiber (E := Chart n) B (Fin p) x) :=
  fun _ ↦ inferInstance

def cotangent (j : A.Index) (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) :
    Chart n →L[ℝ] ℝ :=
  ξ.comp (ChartTangentMaps.inverseTangent (A.chart j) (A.chart j x))

structure Geometry where
  metric : ∀ p : ℕ,HermitianMetric.ContinuousMetric (Column n r p)
    (DualFormBundle.Fiber (E := Chart n) B (Fin p))
  smooth : ∀ p,(A.formCover (Fin p)).SmoothHermitian (metric p)
  induced : ∀ j (x : M),x ∈ (A.chart j).source → ∃ (b : Frame n) (e : Gauge r),
    (∀ ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ,
      (∑ i,cotangent A j x ξ (b i)^2) = ‖ξ‖^2) ∧
    (∀ p (u v : Column n r p),let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
      ((metric p).form x).inner (L u) (L v) = formPair b e u v)

variable [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

namespace Geometry
variable {A} (G : Geometry A)

def block (p : ℕ) (j : A.Index) : Chart n → Block (rank n r p) :=
  (A.formCover (Fin p)).metricBlock (G.metric p) (A.formCover (Fin p)).canonicalDensity j

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem weight (p : ℕ) (j : A.Index) : FrameWeight (A.chart j).target (G.block p j) := by
  let C := A.formCover (Fin p)
  exact ⟨C.metricBlock_smooth (G.metric p) C.canonicalDensity (G.smooth p)
    C.canonicalDensity_smooth j,fun _ hy ↦
      (C.metricBlock_positive (G.metric p) C.canonicalDensity j hy).injective⟩

end Geometry

end ANNS.Hodge
