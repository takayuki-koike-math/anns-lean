module

public import ANNS.ChapterI.HodgeMaximalAdjoint
public import ANNS.ChapterI.HodgeMaximalEnergy
public import ANNS.ChapterI.RiemannianSmallCutoffs

/-! # ANNS I.8.63 — the complete Riemannian manifold theorem

The hypotheses do not include a cutoff family, regularity, or any graph-closure or essential self-adjointness assumption. Parallel frames imply Flat. Zero incoming degree is represented by the zero map, so its joint domain is the outgoing domain.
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

variable {A} (G : Geometry A)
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

theorem complete_derivative_density (hΓ : Flat Γ) (p : ℕ) {u : L p} {v : L (p+1)}
    (h : (u,v) ∈ (D p).maximal.graph) :
    ∃ f : ℕ → Tests A p,Tendsto (fun i ↦ J p (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J (p+1) ((derivative A Γ p).tests (f i))) atTop (𝓝 v) :=
  derivative_density G Γ hμ complete_small_cutoffs hΓ p h

theorem complete_delta_density (hΓ : Flat Γ) (p : ℕ) {u : L (p+1)} {v : L p}
    (h : (u,v) ∈ (D p).dual.maximal.graph) :
    ∃ f : ℕ → Tests A (p+1),Tendsto (fun i ↦ J (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J p ((delta G Γ p).tests (f i))) atTop (𝓝 v) :=
  delta_density G Γ hμ complete_small_cutoffs hΓ p h

theorem complete_joint_density (p : ℕ) {u : L (p+1)} {v : L (p+2)} {w : L p}
    (hd : (u,v) ∈ (D (p+1)).maximal.graph) (hc : (u,w) ∈ (D p).dual.maximal.graph) :
    ∃ f : ℕ → Tests A (p+1),Tendsto (fun i ↦ J (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J (p+2) ((derivative A Γ (p+1)).tests (f i))) atTop (𝓝 v) ∧
      Tendsto (fun i ↦ J p ((delta G Γ p).tests (f i))) atTop (𝓝 w) :=
  joint_density G Γ hμ complete_small_cutoffs p hd hc

theorem complete_maximal_adjoint (hΓ : Flat Γ) (p : ℕ) :
    (D p).maximal.adjoint = (D p).dual.maximal :=
  maximal_adjoint G Γ hμ complete_small_cutoffs hΓ p

theorem complete_maximal_adjoint_dual (hΓ : Flat Γ) (p : ℕ) :
    (D p).dual.maximal.adjoint = (D p).maximal :=
  maximal_adjoint_dual G Γ hμ complete_small_cutoffs hΓ p

theorem complete_maximal_pairing (hΓ : Flat Γ) (p : ℕ) {u w : L p} {v z : L (p+1)}
    (hu : (u,v) ∈ (D p).maximal.graph) (hz : (z,w) ∈ (D p).dual.maximal.graph) :
    inner ℂ v z = inner ℂ u w :=
  maximal_pairing G Γ hμ complete_small_cutoffs hΓ p hu hz

theorem complete_weak_energy (p : ℕ) {u v : L (p+1)} (h : WeakLaplace G Γ μ (p+1) u v) :
    ∃ a : L (p+2),∃ c : L p,
      (u,a) ∈ (D (p+1)).maximal.graph ∧ (u,c) ∈ (D p).dual.maximal.graph ∧
      inner ℂ u v = (‖a‖:ℂ)^2 + (‖c‖:ℂ)^2 :=
  weak_energy G Γ hμ complete_small_cutoffs p h

theorem complete_weak_energy_zero {u v : L 0} (h : WeakLaplace G Γ μ 0 u v) :
    ∃ a : L 1,(u,a) ∈ (D 0).maximal.graph ∧ inner ℂ u v = (‖a‖:ℂ)^2 :=
  weak_energy_zero G Γ hμ complete_small_cutoffs h

end ANNS.Hodge
