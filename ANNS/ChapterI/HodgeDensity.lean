module

public import ANNS.ChapterI.HodgeMaximalSquare

/-! # ANNS I.8.63(i)–(iii) — approximation in individual and joint graph norms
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

/-- I.8.63(i). The approximants are compactly supported smooth forms. -/
theorem derivative_density (hΓ : Flat Γ) (p : ℕ) {u : L p} {v : L (p+1)}
    (h : (u,v) ∈ (D p).maximal.graph) :
    ∃ f : ℕ → Tests A p,Tendsto (fun i ↦ J p (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J (p+1) ((derivative A Γ p).tests (f i))) atTop (𝓝 v) := by
  rw [(D p).maximal_graph (G.dense μ (p+1))] at h
  cases p with
  | zero =>
    exact (D 0).single_density (zeroPair G μ) (G.dense μ 1)
      (fun _ ↦ map_zero _) (no_defect_zero G Γ hμ hw) h
  | succ p =>
    exact (D (p+1)).single_density (D p).dual (G.dense μ _)
      (tests_square Γ hΓ p) (no_defect_succ G Γ hμ hw p) h

/-- I.8.63(ii). The incoming formal adjoint. -/
theorem delta_density (hΓ : Flat Γ) (p : ℕ) {u : L (p+1)} {v : L p}
    (h : (u,v) ∈ (D p).dual.maximal.graph) :
    ∃ f : ℕ → Tests A (p+1),Tendsto (fun i ↦ J (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J p ((delta G Γ p).tests (f i))) atTop (𝓝 v) :=
  (D p).dual.single_density (D (p+1)) (G.dense μ _) (dual_square G Γ hμ hΓ p)
    ((D (p+1)).swap_noDefect (D p).dual rfl (no_defect_succ G Γ hμ hw p))
    (((D p).dual.maximal_graph (G.dense μ p) _ _).mp h)

/-- I.8.63(iii). A single approximating sequence works for both graphs, even with curvature. -/
theorem joint_density (p : ℕ) {u : L (p+1)} {v : L (p+2)} {w : L p}
    (hd : (u,v) ∈ (D (p+1)).maximal.graph) (hc : (u,w) ∈ (D p).dual.maximal.graph) :
    ∃ f : ℕ → Tests A (p+1),Tendsto (fun i ↦ J (p+1) (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ J (p+2) ((derivative A Γ (p+1)).tests (f i))) atTop (𝓝 v) ∧
      Tendsto (fun i ↦ J p ((delta G Γ p).tests (f i))) atTop (𝓝 w) :=
  (D (p+1)).joint_density (D p).dual rfl (G.dense μ _) (G.dense μ _)
    (no_defect_succ G Γ hμ hw p)
    (((D (p+1)).maximal_graph (G.dense μ _) _ _).mp hd)
    (((D p).dual.maximal_graph (G.dense μ _) _ _).mp hc)

end ANNS.Hodge
