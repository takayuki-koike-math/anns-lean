module

import ANNS.ChapterI.HodgeComplete

/-! ANNS I.8.63. Completeness implies mutual adjoints and the weak energy identity. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS Hodge SmoothBundle.CoordinateCover BundleConnection EllipticLocal
open scoped ContDiff Manifold

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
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
variable [CompleteSpace M] [IsRiemannianManifold 𝓘(ℝ,Fin n → ℝ) M]
variable (Γ : Atlas A)
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsRiemannianVolume n μ)
variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

local notation "D" => differential G Γ hμ
local notation "J" => G.embed μ
local notation "L" => G.L2 μ

open RiemannianCutoff


example (hp : ParallelFrames A Γ) (p : ℕ) : (D p).dual.maximal.adjoint = (D p).maximal :=
  Hodge.complete_maximal_adjoint_dual G Γ hμ (Hodge.flat_of_parallel Γ hp) p

example (p : ℕ) {u v : L (p+1)} (h : Hodge.WeakLaplace G Γ μ (p+1) u v) :
    ∃ a : L (p+2),∃ c : L p,
      (u,a) ∈ (D (p+1)).maximal.graph ∧ (u,c) ∈ (D p).dual.maximal.graph ∧
      inner ℂ u v = (‖a‖:ℂ)^2 + (‖c‖:ℂ)^2 :=
  Hodge.complete_weak_energy G Γ hμ p h
