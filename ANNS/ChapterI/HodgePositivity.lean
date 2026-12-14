module

public import ANNS.ChapterI.HodgeHarmonic
public import ANNS.ChapterI.HodgeStrongEllipticity
public import ANNS.ChapterI.EllipticNoDefect

/-! # ANNS I.8.63 — eliminating the deficiency space of the Hodge Laplacian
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

include hμ in
theorem laplacian_symmetric (p : ℕ) :
    (A.formCover (Fin p)).SymmetricOnTests (G.metric p) μ (laplacian G Γ p).toPDE := by
  intro u v hv
  change G.pair μ ((laplacian G Γ p).map u) v = G.pair μ u ((laplacian G Γ p).map v)
  rw [← G.pair_swap μ _ u]
  cases p with
  | zero => rw [energy_zero G Γ hμ u v (.inr hv),energy_zero G Γ hμ v u (.inl hv),G.pair_swap]
  | succ p =>
    rw [energy G Γ hμ u v (.inr hv),energy G Γ hμ v u (.inl hv),map_add,G.pair_swap,G.pair_swap]

include hμ in
theorem laplacian_nonnegative (p : ℕ) :
    (A.formCover (Fin p)).NonnegativeOnTests (G.metric p) μ (laplacian G Γ p).toPDE := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  intro u hu
  change 0 ≤ (G.pair μ ((laplacian G Γ p).map u) u).re
  cases p with
  | zero =>
    rw [energy_zero G Γ hμ u u (.inr hu)]
    exact G.pair_nonneg μ ((derivative A Γ 0).test hu)
  | succ p =>
    rw [energy G Γ hμ u u (.inr hu),Complex.add_re]
    exact add_nonneg (G.pair_nonneg μ ((derivative A Γ (p+1)).test hu))
      (G.pair_nonneg μ ((delta G Γ p).test hu))

include hμ in
theorem laplacian_no_defect [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hw : SmallCutoffs n M) (p : ℕ) :
    GraphCore.NoDefect ((A.formCover (Fin p)).testInclusion (G.metric p) μ)
      ((A.formCover (Fin p)).compactDifferentialOperator (laplacian G Γ p).toPDE) := by
  refine (A.formCover (Fin p)).no_defect (G.metric p) hμ _ (G.smooth p) hw ?_
    (laplacian_elliptic G Γ p) (laplacian_symmetric G Γ hμ p) (laplacian_nonnegative G Γ hμ p)
  intro x ξ v
  rw [laplacian_symbol,Complex.coe_smul]

end ANNS.Hodge
