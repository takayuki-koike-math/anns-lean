module

import ANNS.ChapterI.HodgeMaximalAdjoint
import ANNS.ChapterI.HodgeMaximalEnergy

/-! ANNS I.8.63. The adjoint and the triple graph norm for the same bundle. -/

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
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 1600000
variable [T2Space M] (Γ : Atlas A)
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)
variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

local notation "D" => differential G Γ hμ
local notation "J" => G.embed μ
local notation "L" => G.L2 μ

variable (hw : SmallCutoffs n M)
include hw

example (hp : ParallelFrames A Γ) (p : ℕ) : (D p).maximal.adjoint = (D p).dual.maximal :=
  Hodge.maximal_adjoint G Γ hμ hw (Hodge.flat_of_parallel Γ hp) p

example (p : ℕ) {u : L (p+1)} {v : L (p+2)} {w : L p}
    (hd : (u,v) ∈ (D (p+1)).maximal.graph) (hc : (u,w) ∈ (D p).dual.maximal.graph) :
    ∃ f : ℕ → Tests A (p+1),Filter.Tendsto (fun i ↦ J (p+1) (f i)) Filter.atTop (𝓝 u) ∧
      Filter.Tendsto (fun i ↦ J (p+2) ((derivative A Γ (p+1)).tests (f i))) Filter.atTop (𝓝 v) ∧
      Filter.Tendsto (fun i ↦ J p ((delta G Γ p).tests (f i))) Filter.atTop (𝓝 w) :=
  Hodge.joint_density G Γ hμ hw p hd hc
