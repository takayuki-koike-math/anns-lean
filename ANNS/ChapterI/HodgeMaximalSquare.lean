module

public import ANNS.ChapterI.HodgeMaximal

/-! # ANNS I.8.63 — the test complex, the dual complex and the shifted range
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
variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 1600000
local notation "D" => differential G Γ hμ
local notation "J" => G.embed μ
local notation "L" => G.L2 μ

theorem dual_square (hΓ : Flat Γ) (p : ℕ) (y : Tests A (p+2)) :
    (D p).b ((D (p+1)).b y) = 0 := by
  let x := (D p).b ((D (p+1)).b y)
  have h : inner ℂ ((D p).j x) ((D p).j ((D p).b ((D (p+1)).b y))) = 0 := by
    rw [← (D p).ibp]
    change inner ℂ ((D (p+1)).j ((D p).a x)) ((D (p+1)).j ((D (p+1)).b y)) = 0
    rw [← (D (p+1)).ibp,show (D (p+1)).a ((D p).a x) = 0 from tests_square Γ hΓ p x,
      map_zero,inner_zero_left]
  apply (A.formCover (Fin p)).testInclusion_injective (G.metric p) μ
  rw [map_zero]
  exact inner_self_eq_zero.mp (show inner ℂ (J p x) (J p x) = 0 from h)

variable (hw : SmallCutoffs n M)
include hw

theorem no_defect_zero :
    GraphCore.NoDefect (J 0) ((D 0).laplace (zeroPair G μ)) := by
  intro u hu
  apply laplacian_no_defect G Γ hμ hw 0 u
  intro x
  have h := hu x
  rw [GraphCore.Pair.laplace,show (zeroPair G μ).b ((zeroPair G μ).a x) = 0 from rfl,add_zero] at h
  exact h

theorem no_defect_succ (p : ℕ) :
    GraphCore.NoDefect (J (p+1)) ((D (p+1)).laplace (D p).dual) :=
  laplacian_no_defect G Γ hμ hw (p+1)

end ANNS.Hodge
