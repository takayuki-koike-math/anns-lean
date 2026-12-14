module

public import ANNS.ChapterI.HodgeMaximalSquare

/-! # ANNS I.8.63(v) — a weak L² Laplacian gives both first derivatives in L² and the energy identity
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

def WeakLaplace (μ : Measure M) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (p : ℕ) (u v : G.L2 μ p) : Prop :=
  ∀ x : Tests A p,inner ℂ (G.embed μ p ((laplacian G Γ p).tests x)) u = inner ℂ (G.embed μ p x) v

variable (hw : SmallCutoffs n M)
include hw

theorem weak_energy (p : ℕ) {u v : L (p+1)} (h : WeakLaplace G Γ μ (p+1) u v) :
    ∃ a : L (p+2),∃ c : L p,
      (u,a) ∈ (D (p+1)).maximal.graph ∧ (u,c) ∈ (D p).dual.maximal.graph ∧
      inner ℂ u v = (‖a‖:ℂ)^2 + (‖c‖:ℂ)^2 := by
  obtain ⟨a,c,ha,hc,he⟩ := (D (p+1)).joint_energy (D p).dual rfl
    (no_defect_succ G Γ hμ hw p) (u := u) (v := v) h
  exact ⟨a,c,((D (p+1)).maximal_graph (G.dense μ _) _ _).mpr ha,
    ((D p).dual.maximal_graph (G.dense μ _) _ _).mpr hc,he⟩

theorem weak_energy_zero {u v : L 0} (h : WeakLaplace G Γ μ 0 u v) :
    ∃ a : L 1,(u,a) ∈ (D 0).maximal.graph ∧ inner ℂ u v = (‖a‖:ℂ)^2 := by
  obtain ⟨a,ha,he⟩ := (D 0).energy (laplacian_no_defect G Γ hμ hw 0) (u := u) (v := v) h
  exact ⟨a,((D 0).maximal_graph (G.dense μ _) _ _).mpr ha,he⟩

end ANNS.Hodge
