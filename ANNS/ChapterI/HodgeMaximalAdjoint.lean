module

public import ANNS.ChapterI.HodgeDensity

/-! # ANNS I.8.63(iv) — mutual unbounded adjoints and integration by parts on maximal domains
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

variable (hw : SmallCutoffs n M) (hΓ : Flat Γ)
include hw hΓ

theorem maximal_adjoint (p : ℕ) :
    (D p).maximal.adjoint = (D p).dual.maximal := by
  cases p with
  | zero =>
    exact (D 0).single_adjoint (zeroPair G μ) (G.dense μ 0) (G.dense μ 1)
      (fun _ ↦ map_zero _) (no_defect_zero G Γ hμ hw)
  | succ p =>
    exact (D (p+1)).single_adjoint (D p).dual (G.dense μ _) (G.dense μ _)
      (tests_square Γ hΓ p) (no_defect_succ G Γ hμ hw p)

theorem maximal_adjoint_dual (p : ℕ) :
    (D p).dual.maximal.adjoint = (D p).maximal :=
  (D p).dual.single_adjoint (D (p+1)) (G.dense μ _) (G.dense μ _)
    (dual_square G Γ hμ hΓ p)
    ((D (p+1)).swap_noDefect (D p).dual rfl (no_defect_succ G Γ hμ hw p))

theorem maximal_pairing (p : ℕ) {u w : L p} {v z : L (p+1)}
    (hu : (u,v) ∈ (D p).maximal.graph) (hz : (z,w) ∈ (D p).dual.maximal.graph) :
    inner ℂ v z = inner ℂ u w := by
  rw [← maximal_adjoint G Γ hμ hw hΓ p,
    LinearPMap.adjoint_graph_eq_graph_adjoint ((D p).maximal_dense (G.dense μ _) (G.dense μ _)),
    Submodule.mem_adjoint_iff] at hz
  exact sub_eq_zero.mp (hz _ _ hu)

end ANNS.Hodge
